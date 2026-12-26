module

public import CoulombBEC.SmallBall
public import CoulombBEC.Rest

/-!
# Translation invariance and a uniform exponential tail for local particle numbers
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {b : Box} {ψ : Amp b.N} {F : FieldFn b.N}

def coShift (N : ℕ) (z : Site) : Torus N := fun a ↦ z a.2

theorem wave_coShift (k : Config N) (z : Site) :
    character k (coShift N z) = waveFn (totalMomentum k) z := by
  rw [character_formula,Fintype.prod_prod_type,totalMomentum]
  change (∏ i, waveFn (k i) z) = _
  suffices ∀ I : Finset (Fin N), (∏ i ∈ I, waveFn (k i) z) = waveFn (∑ i ∈ I, k i) z from
    this univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih => rw [prod_insert hi,sum_insert hi,wave_add,ih]

theorem Ground.translate_all (h : Ground b ψ) (hF : RealWave F ψ) (z : Site) :
    (fun X ↦ F (X + coShift b.N z)) =ᵐ[volume] F := by
  refine fc_unique (translate_norm hF.lp _) hF.lp ?_
  funext k
  rw [fc_translate,wave_coShift,hF.formula]
  by_cases hk : totalMomentum k = 0
  · rw [hk,wave_zero,one_mul]
  · simp [h.rest k hk]

theorem ball_translate (ℓ : ℝ) (z : Site) (X : Torus N) :
    ballCount ℓ z (X + coShift N z) = ballCount ℓ 0 X := by
  have he (i : Fin N) : site (coShift N z) i = z := rfl
  simp only [ballCount,site_add,he,add_sub_cancel_right,sub_zero]

theorem Ground.ball_tail (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hF : RealWave F ψ) (n : ℕ) (z : Site) :
    (∫ X in {X | 8 * momentLevel b.density n ≤ ballCount b.side z X}, ‖F X‖^2) ≤
      (1/2:ℝ) ^ (2*n+4) := by
  let A (z : Site) := {X : Torus b.N | 8 * momentLevel b.density n ≤ ballCount b.side z X}
  have hm (z) : MeasurableSet (A z) := measurableSet_le measurable_const (ball_count_meas _ _)
  have ht := h.count_tail hl hd hF n (hm 0) (fun X hX ↦ by
    change 8 * momentLevel b.density n ≤ ballCount b.side 0 X at hX
    linarith [ball_count_le hl X])
  refine le_trans (le_of_eq ?_) ht
  change (∫ X in A z, ‖F X‖^2) = _
  rw [← integral_indicator (hm z),← integral_indicator (hm 0),
    ← integral_add_right_eq_self _ (coShift b.N z)]
  refine integral_congr_ae ?_
  filter_upwards [h.translate_all hF z] with X hx
  simp [A,Set.indicator,ball_translate,hx]

end CoulombBEC
