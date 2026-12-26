module

public import CoulombBEC.Cover
public import CoulombBEC.Eigen

/-!
# Uniformly controlling clipped kinetic weights of an eigenvector
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ a L : ℝ} {f : Amp N}

theorem free_perm (ℓ : ℝ) (x : Config N) (σ : Equiv.Perm (Fin N)) :
    free ℓ (x ∘ σ) = free ℓ x := Equiv.sum_comp σ fun i ↦ energy ℓ (x i)

def clipped (ℓ a L : ℝ) (f : Amp N) : Amp N :=
  fun x ↦ min (level ℓ a x) L * f x

def control (ℓ a L : ℝ) (f : Amp N) : Amp N :=
  fun x ↦ level ℓ a x * min (level ℓ a x) L * f x ^ 2

theorem Boson.clipped (hf : Boson f) (ℓ a L : ℝ) : Boson (clipped ℓ a L f) := by
  intro σ x
  simp [CoulombBEC.clipped, level, free_perm, hf σ x]

theorem Domain.multiplier (hf : Domain ℓ f) {m : Config N → ℝ} (hm : ∀ x, |m x| ≤ L) :
    Domain ℓ (fun x ↦ m x * f x) := by
  have hs (x : Config N) : (m x * f x) ^ 2 ≤ L ^ 2 * f x ^ 2 := by
    rw [mul_pow, ← sq_abs (m x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm x) 2) (sq_nonneg _)
  refine ⟨(hf.1.mul_left _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hs, ?_⟩
  refine (hf.2.mul_left (L ^ 2)).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _)) fun x ↦ ?_
  rw [mul_left_comm (L ^ 2)]
  exact mul_le_mul_of_nonneg_left (hs x) (free_nonneg _ _)

theorem Domain.clipped (hf : Domain ℓ f) (ha : 1 ≤ a) (hL : 0 ≤ L) :
    Domain ℓ (clipped ℓ a L f) := by
  refine hf.multiplier (L := L) (m := fun x ↦ min (level ℓ a x) L) fun x ↦ ?_
  rw [abs_of_nonneg (le_min (level_pos ha _ _).le hL)]
  exact min_le_right _ _

theorem control_nonneg (ha : 1 ≤ a) (hL : 0 ≤ L) (ℓ : ℝ) (f : Amp N) (x : Config N) :
    0 ≤ control ℓ a L f x :=
  mul_nonneg (mul_nonneg (level_pos ha _ _).le (le_min (level_pos ha _ _).le hL)) (sq_nonneg _)

theorem control_sum (hf : Domain ℓ f) (ha : 1 ≤ a) (hL : 0 ≤ L) :
    HasSum (control ℓ a L f) (a * dot (clipped ℓ a L f) f + grad ℓ (clipped ℓ a L f) f) := by
  have hc := hf.clipped ha hL
  rw [dot_eq, grad]
  convert ((product_summable hc.1 hf.1).hasSum.mul_left a).add (hc.grad_sum hf).hasSum using 1
  ext x
  simp only [control, level, clipped]
  ring

theorem level_sum (hf : Domain ℓ f) (a : ℝ) :
    HasSum (fun x ↦ level ℓ a x * f x ^ 2) (a * mass f + kinetic ℓ f) := by
  simpa only [level, mass, kinetic, add_mul] using (hf.1.hasSum.mul_left a).add hf.2.hasSum

theorem clipped_dot (hf : Domain ℓ f) (ha : 1 ≤ a) (hL : 0 ≤ L) :
    0 ≤ dot (clipped ℓ a L f) f ∧
    dot (clipped ℓ a L f) f ≤ a * mass f + kinetic ℓ f := by
  rw [dot_eq]
  constructor
  · apply tsum_nonneg
    intro x
    rw [clipped, mul_assoc, ← sq]
    exact mul_nonneg (le_min (level_pos ha _ _).le hL) (sq_nonneg _)
  · rw [← (level_sum hf a).tsum_eq]
    refine (product_summable (hf.clipped ha hL).1 hf.1).tsum_le_tsum ?_
      (level_sum hf a).summable
    intro x
    rw [clipped, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)

private theorem scalar_clipping {X Y L : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hL : 0 ≤ L) :
    X ^ 2 * (min X L) ^ 2 ≤ X * min X L * (Y * min Y L) ∨
    Y ^ 2 * (min X L) ^ 2 ≤ X * min X L * (Y * min Y L) := by
  rcases le_total X Y with h | h
  · left
    rw [← mul_pow, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h (min_le_min_right _ h)
      (le_min hx hL) hy) (mul_nonneg hx (le_min hx hL))
  right
  have hp : Y * min X L ≤ X * min Y L := by
    rcases le_total Y L with h' | h'
    · rw [min_eq_left h', mul_comm X]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hy
    rw [min_eq_right h', min_eq_right (h'.trans h)]
    exact mul_le_mul_of_nonneg_right h hL
  calc
    _ = (Y * min X L) * (Y * min X L) := by ring
    _ ≤ (Y * min X L) * (X * min Y L) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hy (le_min hx hL))
    _ = _ := by ring

variable {b : Box} {ψ : Amp b.N} {E δ : ℝ}

theorem control_covers (b : Box) (ψ : Amp b.N) (ha : 1 ≤ a) (hL : 0 ≤ L) :
    Covers b a (control b.side a L ψ) (clipped b.side a L ψ) ψ := by
  intro x y
  rcases scalar_clipping (level_pos ha b.side x).le (level_pos ha b.side y).le hL with hh | hh
  · left
    unfold clipped control
    convert mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg (ψ x)) (sq_nonneg (ψ y)))
      using 1 <;> ring
  right
  unfold clipped control
  convert mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg (ψ x)) (sq_nonneg (ψ y)))
    using 1 <;> ring

theorem Eigen.control (h : Eigen b E ψ) (hr : SmallRows b a δ) (hL : 0 ≤ L) :
    ∑' x, CoulombBEC.control b.side a L ψ x ≤
      2 * |a + E| * (a * mass ψ + kinetic b.side ψ) := by
  have hd := h.1.clipped hr.shift hL
  have he := h.2.2.2 _ hd (h.2.1.clipped b.side a L)
  rw [shiftForm_swap, shiftForm] at he
  have hs := control_sum h.1 hr.shift hL
  have h0 := control_nonneg hr.shift hL b.side ψ
  have hi := hr.interaction h0 hs.summable (control_covers b ψ hr.shift hL) hd.square h.1.square
  have hz : 0 ≤ ∑' x, CoulombBEC.control b.side a L ψ x := tsum_nonneg h0
  obtain ⟨hn, hm⟩ := clipped_dot h.1 hr.shift hL
  have hu := mul_le_mul (le_abs_self (a + E)) hm hn (abs_nonneg _)
  have ht := hs.tsum_eq
  linarith only [hu, he, ht, hz, (abs_le.mp hi).1]

theorem Eigen.regular (h : Eigen b E ψ) : Regular b.side ψ := by
  obtain ⟨a, δ, hr⟩ := small_rows_exist b
  have hs (s : Finset (Config b.N)) : ∑ x ∈ s, level b.side 1 x ^ 2 * ψ x ^ 2 ≤
      2 * |a + E| * (a * mass ψ + kinetic b.side ψ) := by
    let L := ∑ x ∈ s, level b.side a x
    have hp (x : Config b.N) : 0 ≤ level b.side a x := (level_pos hr.shift _ _).le
    have hL : 0 ≤ L := sum_nonneg (fun x _ ↦ hp x)
    refine le_trans ?_ (h.control hr hL)
    refine le_trans ?_ ((control_sum h.1 hr.shift hL).summable.sum_le_tsum s
      (fun _ _ ↦ control_nonneg hr.shift hL _ _ _))
    refine sum_le_sum fun x hx ↦ ?_
    have hle : level b.side a x ≤ L :=
      single_le_sum (f := level b.side a) (fun y _ ↦ hp y) hx
    rw [CoulombBEC.control, min_eq_left hle, ← sq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (level_pos le_rfl b.side x).le (add_le_add hr.shift le_rfl) 2) (sq_nonneg _)
  exact summable_of_sum_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hs

end CoulombBEC
