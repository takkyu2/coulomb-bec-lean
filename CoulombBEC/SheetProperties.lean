module

public import CoulombBEC.SheetFit

/-!
# Positivity, support and collar domination for normalized samples
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

open Sway

variable {k n m : ℕ} [NeZero n] {g : Gate} {R K : ℝ} {a : Sway.Square k → Cell n}

variable {τ E δ : ℝ} {j : PathGrid b τ}

namespace Fits

variable (h : Fits j E δ R a)

include h

theorem pos : 0 < normalizer j.m (profile b R a) := by linarith only [h.low]

theorem nn (x : j.Vertex) : 0 ≤ panelWeight j R a x :=
  (h.weight.weights h.low).1 x

theorem mass : (𝔼 x,panelWeight j R a x) = 1 :=
  (h.weight.weights h.low).2.1

theorem max (x : j.Vertex) : panelWeight j R a x ≤ cap b k densityCap := by
  refine ((h.weight.weights h.low).2.2 x).trans_eq ?_
  unfold cap densityCap
  ring

theorem parcel_low (hd : n ∣ j.m.val) (i : Sway.Square k) :
    1/2 ≤
    normalizer j.m (moved (cloudPDF b.side R) (meshSite (a i))) := by
  rw [moved_mean hd,← sheet_mean hd a]
  exact h.low

end Fits

theorem weight_live {x : j.Vertex} (h : panelWeight j 1 a x ≠ 0) :
    near b a (meshSite x) :=
  profile_live (right_ne_zero_of_mul h)

theorem Fits.collar (h : Fits j E δ 2 a) {x : j.Vertex} (he : near b a (meshSite x)) :
    2*cap b k densityCap ≤ buffer * panelWeight j 2 a x := by
  have hi : (1:ℝ)/2 ≤ (normalizer j.m (profile b 2 a))⁻¹ :=
    by simpa only [one_div] using one_div_le_one_div_of_le h.pos h.high
  calc
    _ = buffer * (1/2 * cap b k (cloudHeight 2)) := by
      unfold cap
      rw [← show buffer*cloudHeight 2/4 = densityCap by rw [buffer_eq]; ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hi (profile_above he)
      (cap_nn _ _ (cloudHeight_pos zero_lt_two).le) (inv_nonneg.mpr h.pos.le)) buffer_pos.le

end Fluct

end CoulombBEC
