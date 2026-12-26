module

public import CoulombBEC.Operator
public import CoulombBEC.Velocity
public import CoulombBEC.Double

/-!
# Regularity of the longitudinal current and the continuity equation
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

theorem Domain.velocity (hf : Domain ℓ f) (i : Fin N) (p : Wave) :
    Square (fun x ↦ CoulombBEC.velocity ℓ p (x i) * f x) := by
  refine (hf.weighted.mul_left (2 * energy ℓ p ^ 2 + 8 * energy ℓ p)).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun x ↦ ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (velocity_sq ℓ p x i) (sq_nonneg _)

theorem Regular.velocity (hf : Regular ℓ f) (i : Fin N) (p : Wave) :
    Domain ℓ (fun x ↦ CoulombBEC.velocity ℓ p (x i) * f x) := by
  refine ⟨hf.domain.velocity i p, ?_⟩
  let C := 2 * energy ℓ p ^ 2 + 8 * energy ℓ p
  have hc : 0 ≤ C := by have := energy_nonneg ℓ p; unfold C; positivity
  refine (Summable.mul_left C hf).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _)) fun x ↦ ?_
  rw [mul_pow, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ (1 + free ℓ x) * (C * (1 + free ℓ x)) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) (velocity_sq ℓ p x i)
        (sq_nonneg _) (add_nonneg zero_le_one (free_nonneg _ _))
    _ = _ := by unfold level; ring

theorem Domain.jet (hf : Domain ℓ f) (i : Fin N) (p : Wave) :
    Square (jet ℓ i p f) := by
  unfold CoulombBEC.jet
  simpa only [sub_eq_add_neg] using (hf.velocity i p).move (-kick i p)

theorem Regular.jet (hf : Regular ℓ f) (i : Fin N) (p : Wave) :
    Domain ℓ (jet ℓ i p f) := by
  unfold CoulombBEC.jet
  simpa only [sub_eq_add_neg] using (hf.velocity i p).shift (-kick i p)

theorem Domain.current (hf : Domain ℓ f) (p : Wave) : Square (current ℓ p f) :=
  Square.sum _ fun i _ ↦ hf.jet i p

theorem Regular.current (hf : Regular ℓ f) (p : Wave) : Domain ℓ (current ℓ p f) :=
  Domain.sum _ fun i _ ↦ hf.jet i p

theorem Square.density (hf : Square f) (p : Wave) : Square (densityMode p f) := by
  rw [density_move]
  exact Square.sum _ fun _ _ ↦ hf.move _

theorem square_density_adjoint (hf : Square f) (hg : Square g) (p : Wave) :
    dot (densityMode p f) g = dot f (densityMode (-p) g) := by
  rw [density_move, density_move, dot_swap,
    Square.dot_sum _ hg (v := fun i ↦ move (-kick i p) f) (fun i _ ↦ hf.move _),
    Square.dot_sum _ hf (v := fun i ↦ move (-kick i (-p)) g) (fun i _ ↦ hg.move _)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [dot_swap, dot_adjoint, kick_neg]

theorem jet_adjoint (ℓ : ℝ) (i : Fin N) (p : Wave) (f g : Amp N) :
    dot (jet ℓ i p f) g = -dot f (jet ℓ i (-p) g) := by
  rw [dot_eq, dot_eq, ← tsum_shift (fun x ↦ jet ℓ i p f x * g x) (kick i p),
    ← neg_one_mul, ← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  simp only [jet, kick_neg, sub_neg_eq_add, add_sub_cancel_right, Pi.add_apply, kick_same,
    velocity_flip]
  ring

theorem current_adjoint (hf : Domain ℓ f) (hg : Domain ℓ g) (p : Wave) :
    dot (current ℓ p f) g = -dot f (current ℓ (-p) g) := by
  rw [current, current, dot_swap, Square.dot_sum _ hg.square (fun i _ ↦ hf.jet i _),
    Square.dot_sum _ hf.square (fun i _ ↦ hg.jet i _), ← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ by rw [dot_swap, jet_adjoint]

theorem lap_density (ℓ : ℝ) (p : Wave) (f : Amp N) :
    lap ℓ (densityMode p f) = densityMode p (lap ℓ f) + current ℓ p f := by
  ext x
  simp only [lap, densityMode, current_apply, Pi.add_apply, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := free_kick ℓ (x - kick i p) i p
  rw [sub_add_cancel] at h
  rw [h, add_mul]

theorem interaction_sum {ι : Type*} (s : Finset ι) (hℓ : 0 < ℓ) (hf : Domain ℓ f)
    {v : ι → Amp N} (hv : ∀ i ∈ s, Domain ℓ (v i)) :
    interaction (green ℓ) f (∑ i ∈ s, v i) = ∑ i ∈ s, interaction (green ℓ) f (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa using interaction_mul (green ℓ) f f 0
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Domain ℓ (v j) := fun j hj ↦ hv j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi, interaction_add hℓ hf
      (hv i (mem_insert_self i s)) (Domain.sum s hs), ih hs]

theorem interaction_density (hℓ : 0 < ℓ) (hf : Domain ℓ f) (hg : Domain ℓ g) (p : Wave) :
    interaction (green ℓ) (densityMode p f) g =
      interaction (green ℓ) f (densityMode (-p) g) := by
  have sum_eq (a c : Amp N) (ha : Domain ℓ a) (hc : Domain ℓ c) (u : Wave) :
      interaction (green ℓ) a (densityMode u c) =
        ∑ i, interaction (green ℓ) a (move (-kick i u) c) := by
    rw [density_move]
    exact interaction_sum _ hℓ ha (fun _ _ ↦ hc.move _)
  rw [interaction_swap, sum_eq _ _ hg hf p, sum_eq _ _ hf hg (-p)]
  exact sum_congr rfl fun i _ ↦ by rw [interaction_swap, interaction_adjoint, kick_neg]

theorem continuity_equation (hℓ : 0 < ℓ) (hf : Regular ℓ f) (hg : Domain ℓ g)
    (E : ℝ) (p : Wave) :
    shiftForm ℓ E (densityMode p f) g = shiftForm ℓ E f (densityMode (-p) g) +
      dot (current ℓ p f) g := by
  rw [shiftForm, shiftForm, grad_eq, lap_density, dot_swap,
    hg.square.dot_add (hf.lap.density p) (hf.domain.current p),
    dot_swap g (densityMode p _), dot_swap g (current ℓ p f), grad_eq,
    square_density_adjoint hf.lap hg.square, interaction_density hℓ hf.domain hg,
    density_adjoint hf.domain hg]
  ring

variable {b : Box} {ψ : Amp b.N} {E : ℝ}

theorem Eigen.current_eq (h : Eigen b E ψ) (g : Amp b.N) (hg : Domain b.side g)
    (hb : Boson g) (p : Wave) :
    shiftForm b.side E (densityMode p ψ) g = dot (current b.side p ψ) g := by
  rw [continuity_equation b.side_pos h.regular hg, h.2.2.2 _ (hg.density _) (hb.density _), zero_add]

end CoulombBEC
