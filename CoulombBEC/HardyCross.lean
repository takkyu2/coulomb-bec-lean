module

public import CoulombBEC.HardyMagnitude
public import CoulombBEC.OffDiagonalBall

/-!
# Pay for multiple nearby spectators only through crossed incidences
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {R ε : ℝ}

omit [DecidableEq ι] in
theorem off_mono {f g : ι → ℝ} (hn : ∀ i, 0 ≤ f i) (hle : ∀ i, f i ≤ g i) :
    offSquare s f ≤ offSquare s g :=
  sum_le_sum fun x _ ↦ mul_le_mul (hle x.1) (hle x.2) (hn _) ((hn _).trans (hle _))

theorem count_off_le (s : Finset ι) (R : ℝ) (r : ι → ℝ) :
    ∑ j ∈ s, innerCount R (r j) ≤ 1 + R^2 * offSquare s (fun j ↦ ballPower R 1 (r j)) := by
  let k := fun j ↦ innerCount R (r j)
  have he := off_eq_sq s k
  have hh (j) : k j ^ 2 = k j := (count_power R (r j)).2.1
  simp_rw [hh] at he
  have h1 : ∑ j ∈ s, k j ≤ 1 + offSquare s k := by
    nlinarith [sq_nonneg ((∑ j ∈ s, k j) - 1)]
  have h2 := off_mono (s := s) (f := k) (g := fun j ↦ R * ballPower R 1 (r j))
    (fun j ↦ (count_power R (r j)).1) (fun j ↦ (count_power R (r j)).2.2)
  refine h1.trans (add_le_add le_rfl (h2.trans_eq ?_))
  rw [offSquare,offSquare,mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem vector_off_le (s : Finset ι) (hr : 0 < R) (hε : 0 < ε) (x : ι → Space) :
    ∑ a, (∑ j ∈ s, hardyVector R ε (x j) a)^2 ≤
      offSquare s (fun j ↦ ballPower R 1 ‖x j‖) + ∑ j ∈ s, regularWeight R ε ‖x j‖ := by
  let v := fun j ↦ hardyVector R ε (x j)
  have he : ∑ a, (∑ j ∈ s, v j a)^2 = ‖∑ j ∈ s, v j‖^2 := by
    rw [← coord_sum_sq]
    simp only [WithLp.ofLp_sum,Finset.sum_apply]
  rw [he]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2
  rw [← off_eq_sq] at hh
  exact hh.trans (add_le_add (off_mono (fun _ ↦ norm_nonneg _) (fun _ ↦ hardy_vector_le hr hε _))
    (sum_le_sum fun _ _ ↦ hardy_vector_sq hr hε _))

theorem diagonal_off_le (s : Finset ι) (hr : 0 < R) (hε : 0 < ε) (x : ι → Space) :
    ∑ j ∈ s, regularWeight R ε ‖x j‖ ≤
      (∑ a, ∑ j ∈ s, hardyPartial R ε a (x j)) + 6/R^2 +
        6 * offSquare s (fun j ↦ ballPower R 1 ‖x j‖) := by
  have hh := sum_le_sum (s := s) fun j _ ↦ hardy_lower hr hε (x j)
  rw [sum_add_distrib,sum_comm,← mul_sum] at hh
  refine hh.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (count_off_le s R (fun j ↦ ‖x j‖)) (by positivity))).trans_eq ?_)
  field_simp
  ring

end CoulombBEC
