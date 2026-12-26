module

public import CoulombBEC.PositionLeak
public import CoulombBEC.OuterForce
public import CoulombBEC.ForceWidth
public import CoulombBEC.RareMotion

/-!
# The exact ground-state spectral cost in one frequency block, with no density-dependent restriction on the probe
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

variable (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (w : Lens b p R r)

def field (d R r P t : ℝ) :=
  fieldExpense d (R/r) P t (nearExpense d (R/r) t) (outerCost d R r t)

variable {s : Finset S} {κ : ℝ}

include h hl hd w

theorem moving_width (hc : Complete b S) (hp : p ≠ 0) (hP : 1 ≤ P) (hd' : P^7 ≤ b.density)
    (hk : Block b ψ p s κ) (hs : ShortMode b.side (R/r) p) :
    (peak b.side p*κ^6)^2 * blockSum b ψ p s ≤ loss b R r p ψ κ
      (b.N * field b.density R r P (energy b.side p))
      (b.N * rareCost b.density (R/r) (energy b.side p)) := by
  obtain ⟨F⟩ := h.eigen.regular.frame
  have hg := far_law b w.size
  have hx := F.near_cap h hl hd hp hs
  have hy := far_cap F h hl hd hp w.large w.positive hs
  obtain ⟨U,hu,hu',htU⟩ := (F.full_cap h hl hp hs hP hd' hg hx hy).realize hs
    (fun ε hε ↦ (F.remainder_finite _ _ _ _ _ h (hg.annular hε)).sub (F.curl_finite _))
    (F.stable_response _ _ _)
  obtain ⟨V,hv,hv',htV⟩ := (rare_cap F h hl hd hp hs).realize hs
    (fun _ _ ↦ F.transportVector_finite _) (F.stable_motion _ _)
  refine (from_fields h hl hd w F hc hp hk (by linarith [hs.strict]) (hg.family hs hp)
    hu hv (spinJet b (R/r) p) htU htV).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hu'
    (mul_le_mul_of_nonneg_left hv' (by positivity))) le_rfl) (by norm_num)

end Zoom

end CoulombBEC
