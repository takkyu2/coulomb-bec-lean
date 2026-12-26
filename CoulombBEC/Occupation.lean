module

public import CoulombBEC.Domain

/-!
# Occupations on the labelled momentum basis

Tonelli is applied to nonnegative series only. No assumption on a reduced
density matrix, or on occupation of the zero mode, enters the sum rules.
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {ψ : Amp N}

theorem countMode_nonneg (x : Config N) (k : Wave) : 0 ≤ countMode k x :=
  sum_nonneg fun _ _ ↦ by split <;> norm_num

theorem countMode_le (x : Config N) (k : Wave) : countMode k x ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ _ : Fin N, (1 : ℝ) := sum_le_sum fun _ _ ↦ by split <;> norm_num
    _ = _ := by simp

theorem Domain.occupation_sum (hψ : Domain ℓ ψ) (k : Wave) :
    Summable (fun x ↦ countMode k x * ψ x ^ 2) :=
  (hψ.1.mul_left (N : ℝ)).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (countMode_nonneg _ _) (sq_nonneg _))
    (fun _ ↦ mul_le_mul_of_nonneg_right (countMode_le _ _) (sq_nonneg _))

theorem occupation_nonneg (ψ : Amp N) (k : Wave) : 0 ≤ occupation ψ k :=
  tsum_nonneg fun _ ↦ mul_nonneg (countMode_nonneg _ _) (sq_nonneg _)

theorem outside_nonneg (ψ : Amp N) (k : Wave) : 0 ≤ outside ψ k := by
  unfold outside; split <;> simp [occupation_nonneg]

@[simp] theorem outside_zero (ψ : Amp N) : outside ψ 0 = 0 := by simp [outside]

theorem count_hasSum (f : Wave → ℝ) (x : Config N) :
    HasSum (fun k ↦ f k * countMode k x) (∑ i, f (x i)) := by
  let g := fun i k ↦ f k * (if x i = k then 1 else 0)
  have hs : ∀ i ∈ (univ : Finset (Fin N)), Summable (g i) := by
    intro i _
    refine summable_of_ne_finset_zero (s := {x i}) fun k hk ↦ ?_
    simp [g, Ne.symm (show k ≠ x i by simpa using hk)]
  have ht : ∀ i, ∑' k, g i k = f (x i) := by
    intro i
    rw [tsum_eq_single (x i)]
    · simp [g]
    exact fun k hk ↦ by simp [g, Ne.symm hk]
  simp only [countMode, mul_sum]
  rw [(summable_sum hs).hasSum_iff, Summable.tsum_finsetSum hs]
  simp only [ht]

theorem weighted_occupation {f : Wave → ℝ} (hf : ∀ k, 0 ≤ f k)
    (h : Summable (fun x ↦ (∑ i, f (x i)) * ψ x ^ 2)) :
    HasSum (fun k ↦ f k * occupation ψ k) (∑' x, (∑ i, f (x i)) * ψ x ^ 2) := by
  let a := fun (x : Config N) (k : Wave) ↦ f k * countMode k x * ψ x ^ 2
  have hp : 0 ≤ Function.uncurry a :=
    fun _ ↦ mul_nonneg (mul_nonneg (hf _) (countMode_nonneg _ _)) (sq_nonneg _)
  have hs (x : Config N) : HasSum (a x) ((∑ i, f (x i)) * ψ x ^ 2) :=
    (count_hasSum f x).mul_right _
  have hm : Summable (Function.uncurry a) := by
    rw [summable_prod_of_nonneg hp]
    refine ⟨fun x ↦ (hs x).summable, ?_⟩
    simpa only [Function.uncurry_apply_pair, fun x ↦ (hs x).tsum_eq] using h
  have h' : Summable fun k ↦ ∑' x, a x k := hm.prod_symm.prod
  have he (k : Wave) : f k * occupation ψ k = ∑' x, a x k := by
    rw [occupation, ← tsum_mul_left]
    exact tsum_congr fun x ↦ by unfold a; ring
  simp_rw [he]
  rw [h'.hasSum_iff, hm.tsum_comm]
  simp_rw [fun x ↦ (hs x).tsum_eq]

theorem Domain.occupation_number (hψ : Domain ℓ ψ) :
    HasSum (occupation ψ) ((N : ℝ) * mass ψ) := by
  have h : Summable (fun x : Config N ↦ (∑ _ : Fin N, (1 : ℝ)) * ψ x ^ 2) := by
    simpa using hψ.1.mul_left (N : ℝ)
  simpa [tsum_mul_left, mass] using weighted_occupation (ψ := ψ) (f := fun _ ↦ 1)
    (fun _ ↦ le_rfl.trans zero_le_one) h

theorem Domain.occupation_kinetic (hψ : Domain ℓ ψ) :
    HasSum (fun k ↦ energy ℓ k * occupation ψ k) (kinetic ℓ ψ) :=
  weighted_occupation (energy_nonneg ℓ) hψ.2

theorem Domain.outside_kinetic (hψ : Domain ℓ ψ) :
    HasSum (fun k ↦ energy ℓ k * outside ψ k) (kinetic ℓ ψ) := by
  convert hψ.occupation_kinetic using 1
  ext k
  by_cases hk : k = 0 <;> simp [hk, outside]

theorem Domain.outside_number (hψ : Domain ℓ ψ) :
    HasSum (outside ψ) ((N : ℝ) * mass ψ - occupation ψ 0) := by
  have hz : HasSum (fun k : Wave ↦ if k = 0 then occupation ψ 0 else 0) (occupation ψ 0) := by
    simpa using hasSum_ite_eq (0 : Wave) (occupation ψ 0)
  convert hψ.occupation_number.sub hz using 1
  ext k
  by_cases hk : k = 0 <;> simp [hk, outside]

theorem excitation_number (hN : 0 < (N : ℝ)) (hψ : Domain ℓ ψ) (hn : mass ψ = 1) :
    HasSum (outside ψ) ((N : ℝ) * (1 - qZero ψ)) := by
  convert hψ.outside_number using 1
  rw [hn, qZero]
  field_simp

theorem qZero_bounds (hN : 0 < (N : ℝ)) (hψ : Domain ℓ ψ) (hn : mass ψ = 1) :
    0 ≤ qZero ψ ∧ qZero ψ ≤ 1 := by
  have hx := (excitation_number hN hψ hn).tsum_eq
  have hpos : 0 ≤ (N : ℝ) * (1 - qZero ψ) := hx ▸ tsum_nonneg (outside_nonneg ψ)
  exact ⟨div_nonneg (occupation_nonneg _ _) hN.le,
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hpos hN)⟩

theorem poincare_finite (hℓ : 0 < ℓ) (hN : 0 < (N : ℝ)) (hψ : Domain ℓ ψ)
    (hn : mass ψ = 1) :
    mesh ℓ ^ 2 * (N * (1 - qZero ψ)) ≤ kinetic ℓ ψ := by
  have h := (excitation_number hN hψ hn).mul_left (mesh ℓ ^ 2)
  rw [← h.tsum_eq, ← hψ.outside_kinetic.tsum_eq]
  apply h.summable.tsum_le_tsum _ hψ.outside_kinetic.summable
  intro k
  by_cases hk : k = 0
  · simp [hk]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mesh_pos hℓ).le (mesh_le_norm (mesh_pos hℓ) hk) 2) (outside_nonneg _ _)

end CoulombBEC
