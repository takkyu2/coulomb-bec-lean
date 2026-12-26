module

public import CoulombBEC.CloudApproximation

/-!
# Uniform control of the smearing error on sets of bounded form norm
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {f : Amp N} {ℓ K R ε : ℝ}

theorem pair_mass_estimate (hf : Domain ℓ f) (q : Wave) :
    |pairs f f q| ≤ (N:ℝ) * cost ℓ f := by
  have hh (i : Fin N) :
      |∑ j, if i = j then 0 else corr f f (transfer i j q)| ≤ cost ℓ f := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
      (g:=fun _ ↦ mass f) fun j _ ↦ ?_).trans ?_)
    · split
      · rw [abs_zero]; exact mass_nonneg _
      exact corr_bound hf _
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_add_of_nonneg_right (kinetic_nonneg ..)
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ ↦ hh i).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))

theorem retained_smear (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2)
    (hn : 0 < (N:ℝ)) (hf : Domain ℓ f) (K : ℝ) :
    |cutInteraction hl K (green ℓ) f f - cutInteraction hl K (softSymbol ℓ R) f f| ≤
      (retained hl K).card * neutralMass R / 2 * cost ℓ f := by
  unfold cutInteraction
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*(N:ℝ)),div_le_iff₀ (by positivity),
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ ↦ 2*neutralMass R *
    (N*cost ℓ f)) fun p _ ↦ ?_).trans_eq ?_)
  · rw [← sub_mul,abs_mul]
    exact mul_le_mul (softSymbol_diff hl hr hs p) (pair_mass_estimate hf p) (abs_nonneg _)
      (mul_pos zero_lt_two (neutralMass_pos hr)).le
  rw [sum_const,nsmul_eq_mul]
  ring

def smearError (hl : 0 < ℓ) (K R : ℝ) :=
  rowConstant ℓ / (2*K) + (retained hl K).card * neutralMass R / 2

theorem smearing_bound (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (hk : 0 < K)
    (hn : 0 < (N:ℝ)) (hf : Domain ℓ f) :
    |interaction (green ℓ) f f - interaction (softSymbol ℓ R) f f| ≤
      smearError hl K R * cost ℓ f := by
  refine (abs_sub_le _ (cutInteraction hl K (green ℓ) f f) _).trans
    ((add_le_add (point_tail hl hn hk hf hf (abs_green_le ℓ))
      ((abs_sub_le _ (cutInteraction hl K (softSymbol ℓ R) f f) _).trans
        (add_le_add (retained_smear hl hr hs hn hf K) ((abs_sub_comm ..).le.trans
          (point_tail hl hn hk hf hf (softSymbol_le hl hr hs)))))).trans_eq ?_)
  unfold smearError
  ring

theorem small_smearing (hl : 0 < ℓ) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R in 𝓝[>] (0:ℝ), smearError hl K R ≤ ε ∧ neutralMass R ≤ ε := by
  let K := rowConstant ℓ / ε
  have h₀ := rowConstant_pos hl
  have hk : 0 < K := div_pos h₀ he
  have ha : rowConstant ℓ / (2*K) = ε/2 := by unfold K; field_simp
  let m := (retained hl K).card
  have hh : Tendsto (fun x : ℝ ↦ profileSup smearProfile * x^2 / 2) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((hi.pow 2).const_mul (profileSup smearProfile)).div_const 2
  have ht : Tendsto (fun x : ℝ ↦ ε/2 + (m:ℝ)*(profileSup smearProfile*x^2/2)/2)
      (𝓝[>] 0) (𝓝 (ε/2)) := by
    simpa using (((hh.const_mul (m:ℝ)).div_const 2).const_add (ε/2))
  refine ⟨K,hk,?_⟩
  filter_upwards [hh.eventually (gt_mem_nhds he),
    ht.eventually (gt_mem_nhds (half_lt_self he)),self_mem_nhdsWithin] with R hb hc hr
  have h' := neutralMass_bound (show 0 < R from hr)
  refine ⟨?_,h'.trans (le_of_lt hb)⟩
  unfold smearError
  rw [ha]
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg m)) zero_le_two)).trans (le_of_lt hc)

end CoulombBEC
