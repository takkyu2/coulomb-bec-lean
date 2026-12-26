module

public import CoulombBEC.StableResponse

/-!
# A one-mode bound in terms of the two force contributions only
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {ψ : Amp b.N} {P M τ x y : ℝ} {G : VectorWave b.N} {S : Set (Amp b.N)}

def fieldExpense (d R P t x y : ℝ) :=
  2 * (2 * (shortBudget d R t + 4 * (2 * (spinBudget R P t +
    WaveFrame.transportExpense d R P t))) + 4 * (2 * (x + y)))

namespace WaveFrame
variable (A : WaveFrame b.side ψ)

theorem full_cap (h : Ground b ψ) (hl : 1 ≤ b.side) (hp : p ≠ 0) (hs : ShortMode b.side R p)
    (hP : 1 ≤ P) (hd : P^7 ≤ b.density) (hg : ForceLaw b R G)
    (hx : FieldCap b R p A.val (A.nearMechanical R p) (b.N*x))
    (hy : FieldCap b R p A.val (A.farMechanical R p G) (b.N*y)) :
    FieldCap b R p A.val (A.correctedField (physicalFamily b R p G) (spinJet b R p) p)
      (b.N * fieldExpense b.density R P (energy b.side p) x y) := by
  have ht := A.residual_cap h hl ((one_le_pow₀ hP).trans hd) hs hp
  have hk := (A.spin_cap h hl hP hd hs).add (A.kinetic_cap h hl hP hd hs hp)
  have hb := (ht.sub hk.twice).add (hx.add hy).twice
  exact (hb.weaken (le_of_eq (by unfold fieldExpense; ring))).congr fun ε hε ↦
    (A.physical_split hg hε).symm

theorem force_width (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hs : ShortMode b.side R p) (hP : 1 ≤ P) (hd : P^11 ≤ b.density)
    (hm : energy b.side p ≤ M) (hM : M ≤ P^2) (ht : 0 < τ) (hg : ForceLaw b R G)
    (hx : FieldCap b R p A.val (A.nearMechanical R p) (b.N*x))
    (hy : FieldCap b R p A.val (A.farMechanical R p G) (b.N*y)) :
    spread b ψ p S ≤ 6*staticConstant*energy b.side p/b.density + τ*peak b.side p^2 + 4/τ *
      (2 * ((peak b.side p)⁻¹^2 * fieldExpense b.density R P (energy b.side p) x y +
        peak b.side p^2 * motionExpense b.density R (energy b.side p)) /
          energy b.side p + radialExpense b.density R P M) := by
  have hd' : P^7 ≤ b.density := (pow_le_pow_right₀ hP (by decide : 7 ≤ (11:ℕ))).trans hd
  obtain ⟨U,hu,hu',htU⟩ := (A.full_cap h hl hp hs hP hd' hg hx hy).realize hs
    (fun ε hε ↦ (A.remainder_finite _ _ _ _ _ h (hg.annular hε)).sub (A.curl_finite _))
    (A.stable_response G R p)
  obtain ⟨V,hv,hv',htV⟩ := (A.motion_cap h hp R).realize hs
    (fun _ _ ↦ A.transportVector_finite _) (A.stable_motion R p)
  refine (A.position_width h hc hl hp hs.pos (by linarith [hs.strict]) hP hd hm hM ht
    (hg.family hs hp) hu hv (spinJet b R p) htU htV).trans ?_
  have hn := b.num_pos
  have he := energy_pos b.side_pos hp
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hu' (sq_nonneg _)) (mul_le_mul_of_nonneg_left hv' (sq_nonneg _)))
    zero_le_two) (mul_nonneg hn.le he.le)).trans_eq ?_
  field_simp

end WaveFrame

end CoulombBEC
