module

public import CoulombBEC.Resolvent
public import CoulombBEC.Square

/-!
# A graph-norm estimate allowing a clipped kinetic multiplier
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {a δ : ℝ} {A f g : Amp b.N}

/-- One of the two kinetic weights suffices, with the choice allowed to vary
from point to point. -/
def Covers (b : Box) (a : ℝ) (A f g : Amp b.N) :=
  ∀ x y, level b.side a x ^ 2 * (f x * g y) ^ 2 ≤ A x * A y ∨
    level b.side a y ^ 2 * (f x * g y) ^ 2 ≤ A x * A y

private theorem half_young {X Y z : ℝ} (h : z ^ 2 ≤ X * Y) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    2 * z ≤ X + Y := by
  by_contra! hlt
  have hh := pow_lt_pow_left₀ hlt (add_nonneg hx hy) (by decide : 2 ≠ 0)
  nlinarith [sq_nonneg (X - Y)]

theorem SmallRows.point (hr : SmallRows b a δ) (i : Fin b.N)
    (x y : Config b.N) (q : Wave) {X Y z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : level b.side a x ^ 2 * z ^ 2 ≤ X * Y) :
    2 * (green b.side q * |z|) ≤
      rowFee b.side a δ q (y i) * X + rowFee b.side a δ q (x i) * Y := by
  have hd := hr.scale
  have hp := zero_lt_one.trans_le hr.shift
  have hw : 0 < a + energy b.side (x i) := add_pos_of_pos_of_nonneg hp (energy_nonneg _ _)
  have h1 : z ^ 2 ≤ inverse b.side a (x i) ^ 2 * (X * Y) := by
    rw [inverse, div_pow, one_pow, one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hw),
      mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hw.le (add_le_add le_rfl (energy_le_free b.side x i)) 2)
      (sq_nonneg z)).trans h
  have he : (green b.side q * |z|) ^ 2 ≤ (δ * green b.side q ^ 2 * X) *
      (inverse b.side a (x i) ^ 2 / δ * Y) := by
    rw [mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by field_simp)
  have h2 := half_young he (by positivity) (by positivity)
  unfold rowFee
  exact h2.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hx)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hy))

theorem SmallRows.point_both (hr : SmallRows b a δ) (hA : ∀ x, 0 ≤ A x)
    (hc : Covers b a A f g) (i : Fin b.N) (x y : Config b.N) (q : Wave) :
    2 * (green b.side q * |f x * g y|) ≤
      rowFee b.side a δ q (y i) * A x + rowFee b.side a δ q (x i) * A y := by
  rcases hc x y with h | h
  · exact hr.point i x y q (hA x) (hA y) h
  rw [mul_comm (A x)] at h
  rw [add_comm]
  exact hr.point i y x q (hA y) (hA x) h

def feeTerm (b : Box) (a δ : ℝ) (A : Amp b.N) (i : Fin b.N)
    (q v : Wave) (x : Config b.N) := rowFee b.side a δ q (x i + v) * A x

theorem SmallRows.fee_sum (hr : SmallRows b a δ) (hA : ∀ x, 0 ≤ A x)
    (hs : Summable A) (i : Fin b.N) (q v : Wave) :
    Summable (feeTerm b a δ A i q v) := by
  refine (hs.mul_left (1 / (b.N : ℝ))).of_nonneg_of_le
    (fun x ↦ mul_nonneg (hr.fee_nonneg _ _) (hA x)) ?_
  intro x
  apply mul_le_mul_of_nonneg_right _ (hA x)
  have h := hr.fee {q} (σ := fun k ↦ x i + v - q + k) (fun _ _ h ↦ add_left_cancel h)
  simpa using h

theorem SmallRows.fee_aggregate (hr : SmallRows b a δ) (hA : ∀ x, 0 ≤ A x)
    (hs : Summable A) (i : Fin b.N) {σ : Wave → Wave} (hinj : Function.Injective σ)
    (s : Finset Wave) :
    ∑ q ∈ s, ∑' x, feeTerm b a δ A i q (σ q) x ≤ 1 / b.N * ∑' x, A x := by
  have hu := fun q (_ : q ∈ s) ↦ hr.fee_sum hA hs i q (σ q)
  rw [← Summable.tsum_finsetSum hu, ← tsum_mul_left]
  refine (summable_sum hu).tsum_le_tsum ?_ (hs.mul_left _)
  intro x
  unfold feeTerm
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (hr.fee s (σ := fun q ↦ x i + σ q) (fun _ _ h ↦ hinj (add_left_cancel h))) (hA x)

theorem SmallRows.corr (hr : SmallRows b a δ) (hA : ∀ x, 0 ≤ A x) (hs : Summable A)
    (hc : Covers b a A f g) (hf : Square f) (hg : Square g)
    {i j : Fin b.N} (hij : i ≠ j) (q : Wave) :
    2 * (green b.side q * |CoulombBEC.corr f g (transfer i j q)|) ≤
      (∑' x, feeTerm b a δ A i q q x) + ∑' x, feeTerm b a δ A i q (-q) x := by
  let v := transfer i j q
  have h1 := hr.fee_sum hA hs i q q
  have h2 := shift_series (hr.fee_sum hA hs i q (-q)) v
  have h3 := hf.corr_sum hg v
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_tsum h3)
    (green_nonneg b.side q)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [← tsum_shift (feeTerm b a δ A i q (-q)) v, ← h1.tsum_add h2, ← tsum_mul_left,
    ← tsum_mul_left]
  refine ((h3.abs.mul_left _).mul_left _).tsum_le_tsum ?_ (h1.add h2)
  intro x
  simpa only [feeTerm, v, Pi.add_apply, transfer_fst hij, add_neg_cancel_right] using
    hr.point_both hA hc i x (x + v) q

theorem SmallRows.pair (hr : SmallRows b a δ) (hA : ∀ x, 0 ≤ A x) (hs : Summable A)
    (hc : Covers b a A f g) (hf : Square f) (hg : Square g)
    {i j : Fin b.N} (hij : i ≠ j) (s : Finset Wave) :
    ∑ q ∈ s, green b.side q * |CoulombBEC.corr f g (transfer i j q)| ≤ 1 / b.N * ∑' x, A x := by
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num)).mp
  rw [mul_sum, two_mul (1 / (b.N : ℝ) * _)]
  refine le_trans ?_ (add_le_add (hr.fee_aggregate hA hs i Function.injective_id s)
    (hr.fee_aggregate hA hs i (σ := fun q ↦ -q) neg_injective s))
  rw [← sum_add_distrib]
  exact sum_le_sum fun q _ ↦ hr.corr hA hs hc hf hg hij q

theorem SmallRows.bound_sum (hr : SmallRows b a δ) (hA : ∀ x, 0 ≤ A x) (hs : Summable A)
    (hc : Covers b a A f g) (hf : Square f) (hg : Square g)
    (s : Finset Wave) :
    ∑ q ∈ s, |green b.side q * pairs f g q| ≤ (b.N : ℝ) * ∑' x, A x := by
  let z (i j : Fin b.N) (q : Wave) :=
    if i = j then 0 else green b.side q * |CoulombBEC.corr f g (transfer i j q)|
  calc
    _ ≤ ∑ q ∈ s, ∑ i, ∑ j, z i j q := by
      refine sum_le_sum fun q _ ↦ ?_
      simp only [abs_mul, abs_of_nonneg (green_nonneg b.side q), pairs]
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (green_nonneg _ _)).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (green_nonneg _ _)).trans ?_
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun j _ ↦ by unfold z; split_ifs <;> simp)
    _ = ∑ i, ∑ j, ∑ q ∈ s, z i j q := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ ∑ _i : Fin b.N, ∑ _j : Fin b.N, 1 / (b.N : ℝ) * ∑' x, A x := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      by_cases h : i = j
      · simp only [z, ite_eq_left h, sum_const_zero]
        exact mul_nonneg (by positivity) (tsum_nonneg hA)
      simpa only [z, ite_eq_right h] using hr.pair hA hs hc hf hg h s
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := b.num_pos
      field_simp

theorem SmallRows.interaction (hr : SmallRows b a δ) (hA : ∀ x, 0 ≤ A x)
    (hs : Summable A) (hc : Covers b a A f g) (hf : Square f) (hg : Square g) :
    |CoulombBEC.interaction (green b.side) f g| ≤ (∑' x, A x) / 4 := by
  have hN := b.num_pos
  have hz := summable_of_sum_le (fun _ ↦ abs_nonneg _) (hr.bound_sum hA hs hc hf hg)
  have hh := Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) (hr.bound_sum hA hs hc hf hg)
  rw [CoulombBEC.interaction, abs_div, abs_of_pos (by positivity : 0 < 4 * (b.N : ℝ))]
  refine (div_le_div_of_nonneg_right ((abs_tsum (Summable.of_abs hz)).trans hh) (by positivity)).trans_eq ?_
  field_simp

end CoulombBEC
