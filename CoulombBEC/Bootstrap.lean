module

public import CoulombBEC.Tangent
public import CoulombBEC.GrowingBox

/-!
# Closing the kinetic and static estimates uniformly in the volume
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {p : Wave} {u : ℝ}

def loss (ℓ : ℝ) {N : ℕ} (f : Amp N) (q : Wave) :=
  |(structureFactor q f - 1) / energy ℓ q| - (structureFactor q f - 1) / energy ℓ q

theorem loss_nonneg (b : Box) (ψ : Amp b.N) (p : Wave) :
    0 ≤ loss b.side ψ p := sub_nonneg.mpr (le_abs_self _)

theorem loss_low (b : Box) (ψ : Amp b.N) (p : Wave) :
    loss b.side ψ p ≤ 2 * (1 / energy b.side p) := by
  have ht := energy_nonneg b.side p
  unfold loss
  rw [abs_div, abs_of_nonneg ht, ← sub_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ht
  rw [sub_le_iff_le_add, abs_le]
  constructor <;> linarith [structure_nonneg p ψ]

theorem loss_high (h : Ground b ψ) (hp : 1 ≤ energy b.side p) :
    loss b.side ψ p ≤ (1 + 6 * deviation b ψ / b.density) * (1 / energy b.side p ^ 2) := by
  have hp' : p ≠ 0 := by
    intro he
    norm_num [he] at hp
  have ht := zero_lt_one.trans_le hp
  have hd := b.density_pos
  have hA := deviation_nonneg b ψ
  have he := static_coarse h hp'
  unfold loss
  rw [abs_div, abs_of_pos ht, ← sub_div, ← mul_div_assoc,
    div_le_div_iff₀ ht (sq_pos_of_pos ht), sub_mul, mul_one]
  rw [← abs_of_pos (sq_pos_of_pos ht), ← abs_mul,
    abs_of_pos (sq_pos_of_pos ht), sub_le_iff_le_add, abs_le]
  simp only [div_eq_mul_inv] at he ⊢
  constructor
  · linarith only [he, hp]
  have hz := mul_nonneg ht.le (div_nonneg hA hd.le)
  rw [div_eq_mul_inv] at hz
  linarith

theorem loss_total (h : Ground b ψ) :
    b.volume * deviation b ψ ≤ ∑' q, loss b.side ψ q := by
  have hs := (coulomb_identity b.side_pos h.1 b.num_pos h.2.2.1).1
  unfold loss
  rw [← deviation_sum, hs.tsum_sub (Summable.of_abs hs)]
  linarith [signed_structure h, kinetic_nonneg b.side ψ]

theorem loss_bound (h : Ground b ψ) (hu : 1 ≤ u) (s : Finset Wave) :
    ∑ q ∈ s, loss b.side ψ q ≤
      2 * (b.volume * shellConstant * u) +
      (1 + 6 * deviation b ψ / b.density) * (b.volume * shellConstant / u) := by
  classical
  have hp := zero_lt_one.trans_le hu
  have hd := b.density_pos
  have ha := deviation_nonneg b ψ
  rw [← sum_filter_add_sum_filter_not s (fun q ↦ energy b.side q < u ^ 2)]
  apply add_le_add
  · refine (sum_le_sum (fun q _ ↦ loss_low b ψ q)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (coulomb_low b.side_pos hp _ fun _ hq ↦ (mem_filter.mp hq).2) (by norm_num)
  refine (sum_le_sum fun q hq ↦ loss_high h
    ((one_le_pow₀ hu (n := 2)).trans (le_of_not_gt (mem_filter.mp hq).2))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (coulomb_high b.side_pos hp _ fun _ hq ↦
    le_of_not_gt (mem_filter.mp hq).2) (by positivity)

theorem bootstrap (h : Ground b ψ) (hu : 1 ≤ u) :
    deviation b ψ ≤ 2 * shellConstant * u +
      (1 + 6 * deviation b ψ / b.density) * (shellConstant / u) := by
  apply (mul_le_mul_iff_right₀ b.vol_pos).mp
  refine (loss_total h).trans ((Real.tsum_le_of_sum_le (loss_nonneg b ψ)
    (loss_bound h hu)).trans_eq ?_)
  ring

theorem splitRadius_ge : 1 ≤ splitRadius := by
  unfold splitRadius
  linarith [shellConstant_pos]

theorem staticConstant_pos : 0 < staticConstant :=
  mul_pos (mul_pos (by norm_num) shellConstant_pos) (zero_lt_one.trans_le splitRadius_ge)

theorem deviation_bound (h : Ground b ψ) (hd : 1 ≤ b.density) :
    deviation b ψ ≤ staticConstant := by
  have ha := deviation_nonneg b ψ
  have hc := shellConstant_pos
  have hr := splitRadius_ge
  have hr' := zero_lt_one.trans_le hr
  have hx : 6 * (shellConstant / splitRadius) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hr']
    unfold splitRadius
    linarith
  have ht := bootstrap h hr
  have h1 := div_le_self (by positivity : 0 ≤ 6 * deviation b ψ) hd
  have h2 := div_le_self hc.le hr
  have h3 := mul_le_mul_of_nonneg_right h1 (div_nonneg hc.le hr'.le)
  have h4 := mul_le_mul_of_nonneg_right hx ha
  unfold staticConstant
  linarith only [ht, h2, h3, h4, le_mul_of_one_le_right hc.le hr]

theorem uniform_kinetic (h : Ground b ψ) (hd : 1 ≤ b.density) :
    kinetic b.side ψ ≤ b.volume * (staticConstant / 4) := by
  linarith only [kinetic_by_deviation h, mul_le_mul_of_nonneg_left
    (deviation_bound h hd) b.vol_pos.le]

theorem kinetic_depletion (h : Ground b ψ) (hd : 1 ≤ b.density) :
    1 - qZero ψ ≤ staticConstant / (16 * π ^ 2) * (b.side ^ 2 / b.density) := by
  have hx := (poincare_finite b.side_pos b.num_pos h.1 h.2.2.1).trans (uniform_kinetic h hd)
  have hm := mesh_pos b.side_pos
  have hv := b.vol_pos
  have hd' := b.density_pos
  apply (mul_le_mul_iff_right₀ b.num_pos).mp
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hm)).mp
  refine hx.trans_eq ?_
  have hl := b.side_pos
  rw [b.number, mesh]
  field_simp
  ring

theorem complex_kinetic {z : State b.N} (h : ComplexGround b z) (hd : 1 ≤ b.density) :
    kinetic b.side (realPart z) + kinetic b.side (imagPart z) ≤ b.volume * (staticConstant / 4) :=
  h.bound (fun a g ↦ kinetic_scale b.side g a) (fun _ hg ↦ uniform_kinetic hg hd)

theorem finite_bec {z : State b.N} (h : ComplexGround b z) (hd : 1 ≤ b.density) :
    1 - complexQ z ≤ staticConstant / (16 * π ^ 2) * (b.side ^ 2 / b.density) := by
  have he := h.bound (Q := fun g ↦ mass g - qZero g)
    (fun t g ↦ by rw [mass_scale, qZero_scale, mul_sub])
    (M := staticConstant / (16 * π ^ 2) * (b.side ^ 2 / b.density))
    (fun g hg ↦ by rw [hg.2.2.1]; exact kinetic_depletion hg hd)
  have hn := h.2.1
  unfold complexMass at hn
  unfold complexQ
  linarith

theorem subcritical_bec {ι : Type*} {l : Filter ι} {B : ι → Box}
    {z : (i : ι) → State (B i).N} (h : ∀ i, ComplexGround (B i) (z i))
    (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hL : Tendsto (fun i ↦ (B i).side ^ 2 / (B i).density) l (𝓝 0)) :
    Tendsto (fun i ↦ complexQ (z i)) l (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := hL.const_mul (staticConstant / (16 * π ^ 2))
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [hd.eventually (eventually_ge_atTop 1)] with i hi
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (complexQ_bounds (h i)).2)]
  exact finite_bec (h i) hi

end CoulombBEC
