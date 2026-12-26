module

public import CoulombBEC.Ground

/-!
# Real polarization of the full Coulomb form
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g h : Amp N}

theorem dot_eq (f g : Amp N) : dot f g = ∑' x, f x * g x := by simp [dot, corr]

@[simp] theorem dot_self (f : Amp N) : dot f f = mass f := corr_self_zero f

theorem dot_swap (f g : Amp N) : dot f g = dot g f := by
  simpa only [dot, neg_zero] using corr_neg f g 0

theorem corr_add (hf : Domain ℓ f) (hg : Domain ℓ g) (hh : Domain ℓ h) (v : Config N) :
    corr f (g + h) v = corr f g v + corr f h v := by
  simp only [corr, Pi.add_apply, mul_add, (hf.corr_sum hg v).tsum_add (hf.corr_sum hh v)]

theorem corr_mul (f g : Amp N) (t : ℝ) (v : Config N) :
    corr f (t • g) v = t * corr f g v := by
  rw [corr, corr, ← tsum_mul_left]
  exact tsum_congr fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem dot_add (hf : Domain ℓ f) (hg : Domain ℓ g) (hh : Domain ℓ h) :
    dot f (g + h) = dot f g + dot f h := corr_add hf hg hh _

theorem dot_mul (f g : Amp N) (t : ℝ) : dot f (t • g) = t * dot f g := corr_mul f g t _

theorem dot_sub (hf : Domain ℓ f) (hg : Domain ℓ g) (hh : Domain ℓ h) :
    dot f (g - h) = dot f g - dot f h := by
  rw [sub_eq_add_neg, dot_add hf hg hh.neg, ← neg_one_smul ℝ h, dot_mul, neg_one_mul, sub_eq_add_neg]

theorem dot_sum {ι : Type*} (s : Finset ι) (hf : Domain ℓ f)
    {v : ι → Amp N} (hv : ∀ i ∈ s, Domain ℓ (v i)) :
    dot f (∑ i ∈ s, v i) = ∑ i ∈ s, dot f (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_eq]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Domain ℓ (v j) := fun j hj ↦ hv j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi, dot_add hf (hv i (mem_insert_self i s)) (Domain.sum s hs), ih hs]

theorem Domain.grad_sum (hf : Domain ℓ f) (hg : Domain ℓ g) :
    Summable (fun x ↦ free ℓ x * (f x * g x)) := by
  refine Summable.of_abs ((hf.2.add hg.2).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun x ↦ ?_)
  rw [abs_mul, abs_of_nonneg (free_nonneg _ _), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (free_nonneg _ _)
  linarith [abs_product_bound (f x) (g x), abs_nonneg (f x * g x)]

theorem grad_swap (ℓ : ℝ) (f g : Amp N) : grad ℓ f g = grad ℓ g f :=
  tsum_congr fun _ ↦ by rw [mul_comm (f _)]

theorem grad_add (hf : Domain ℓ f) (hg : Domain ℓ g) (hh : Domain ℓ h) :
    grad ℓ f (g + h) = grad ℓ f g + grad ℓ f h := by
  simp only [grad, Pi.add_apply, mul_add, (hf.grad_sum hg).tsum_add (hf.grad_sum hh)]

theorem grad_mul (ℓ : ℝ) (f g : Amp N) (t : ℝ) :
    grad ℓ f (t • g) = t * grad ℓ f g := by
  rw [grad, grad, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem pairs_swap (f g : Amp N) (q : Wave) : pairs f g q = pairs g f q := by
  rw [pairs, pairs, sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j
  · simp [h]
  rw [ite_eq_right (Ne.symm h), ite_eq_right h, ← corr_neg, transfer, transfer, neg_sub]

theorem pairs_add (hf : Domain ℓ f) (hg : Domain ℓ g) (hh : Domain ℓ h) (q : Wave) :
    pairs f (g + h) q = pairs f g q + pairs f h q := by
  unfold pairs
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  split
  · simp
  exact corr_add hf hg hh _

theorem pairs_mul (f g : Amp N) (t : ℝ) (q : Wave) :
    pairs f (t • g) q = t * pairs f g q := by
  simp only [pairs, mul_sum, mul_ite, mul_zero, corr_mul]

theorem interaction_swap (v : Wave → ℝ) (f g : Amp N) :
    interaction v f g = interaction v g f := by simp only [interaction, pairs_swap f g]

theorem interaction_add (hℓ : 0 < ℓ) (hf : Domain ℓ f) (hg : Domain ℓ g) (hh : Domain ℓ h) :
    interaction (green ℓ) f (g + h) = interaction (green ℓ) f g + interaction (green ℓ) f h := by
  simp only [interaction, pairs_add hf hg hh, mul_add,
    (interaction_summable hℓ hf hg (abs_green_le _)).tsum_add
      (interaction_summable hℓ hf hh (abs_green_le _)), add_div]

theorem interaction_mul (v : Wave → ℝ) (f g : Amp N) (t : ℝ) :
    interaction v f (t • g) = t * interaction v f g := by
  rw [interaction, interaction, ← mul_div_assoc, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun q ↦ by rw [pairs_mul, mul_left_comm]

theorem shiftForm_swap (ℓ E : ℝ) (f g : Amp N) :
    shiftForm ℓ E f g = shiftForm ℓ E g f := by
  rw [shiftForm, shiftForm, grad_swap, interaction_swap, dot_swap]

theorem shiftForm_diag (ℓ E : ℝ) (f : Amp N) :
    shiftForm ℓ E f f = form ℓ f - E * mass f := by
  simp only [shiftForm, form, dot_self, grad, kinetic, sq]

theorem shiftForm_add (hℓ : 0 < ℓ) (hf : Domain ℓ f) (hg : Domain ℓ g) (hh : Domain ℓ h)
    (E : ℝ) : shiftForm ℓ E f (g + h) = shiftForm ℓ E f g + shiftForm ℓ E f h := by
  rw [shiftForm, shiftForm, shiftForm, grad_add hf hg hh, interaction_add hℓ hf hg hh, dot_add hf hg hh]
  ring

theorem shiftForm_mul (ℓ E : ℝ) (f g : Amp N) (t : ℝ) :
    shiftForm ℓ E f (t • g) = t * shiftForm ℓ E f g := by
  simp only [shiftForm, grad_mul, interaction_mul, dot_mul]
  ring

theorem shiftForm_sub (hℓ : 0 < ℓ) (hf : Domain ℓ f) (hg : Domain ℓ g) (hh : Domain ℓ h)
    (E : ℝ) : shiftForm ℓ E f (g - h) = shiftForm ℓ E f g - shiftForm ℓ E f h := by
  rw [sub_eq_add_neg, shiftForm_add hℓ hf hg hh.neg, ← neg_one_smul ℝ h,
    shiftForm_mul, neg_one_mul, sub_eq_add_neg]

theorem shiftForm_sum {ι : Type*} (s : Finset ι) (hℓ : 0 < ℓ) (hf : Domain ℓ f)
    {v : ι → Amp N} (hv : ∀ i ∈ s, Domain ℓ (v i)) (E : ℝ) :
    shiftForm ℓ E f (∑ i ∈ s, v i) = ∑ i ∈ s, shiftForm ℓ E f (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa using shiftForm_mul ℓ E f f 0
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Domain ℓ (v j) := fun j hj ↦ hv j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi, shiftForm_add hℓ hf
      (hv i (mem_insert_self i s)) (Domain.sum s hs), ih hs]

end CoulombBEC
