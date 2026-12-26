module

public import CoulombBEC.LowerLeak
public import CoulombBEC.PositionWidth

/-!
# Blockwise estimate from a position-space stress and transport vector
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

variable (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (w : Lens b p R r)

open MeasureTheory
open WaveFrame
variable {J : TransportFamily b} {U V : VectorWave b.N}

variable {s : Finset S} {κ : ℝ}

include h hl hd w

theorem from_fields (F : WaveFrame b.side ψ) (hc : Complete b S) (hp : p ≠ 0)
    (hk : Block b ψ p s κ) (hs : R/r < b.side/2) (hj : J.Valid (R/r) p) (hU : FiniteField U) (hV : FiniteField V)
    (K : ℝ → SkewJet b.side b.N)
    (hu : ∀ a, Tame b.side F.val (fun ε ↦ F.correctedField J K p ε a) (U a))
    (hv : ∀ a, Tame b.side F.val (fun ε ↦ F.transportVector (J.v ε) a) (V a)) :
    (peak b.side p*κ^6)^2 * blockSum b ψ p s ≤ loss b R r p ψ κ (fieldMass U) (fieldMass V) := by
  let B (i : S) := Classical.choice (hc.1.eigen i).regular.frame
  refine two_costs h hl hd w hc hp hs hk (F.bessel h hc.1 B hU) (F.bessel h hc.1 B hV) fun i ↦ ?_
  have hz := hc.1.eigen i
  refine F.source_eq (B i) J h hz w.size hs hj ?_
    (F.tame_flux (B i) h hz.1 (U := fun ε ↦ F.transportVector (J.v ε)) hv)
  refine (F.tame_flux (B i) h hz.1 (U := F.correctedField J K p) hu).congr' ?_
  filter_upwards [hj.2] with ε hε
  rw [correctedField,F.functional_sub (B i) h hz.1 (F.remainder_finite _ _ _ _ _ h hε)
    (F.curl_finite (K ε)),F.curl_zero (B i) _ h hz.1,sub_zero]
  rfl

end Zoom

end CoulombBEC
