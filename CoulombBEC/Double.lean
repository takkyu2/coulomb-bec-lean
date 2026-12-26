module

public import CoulombBEC.Translation

/-!
# The double commutator of density with the point-charge Hamiltonian
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

theorem free_cross (ℓ : ℝ) (x : Config N) (i j : Fin N) (p : Wave) :
    free ℓ (x + kick i p) + free ℓ (x - kick j p) -
    free ℓ x - free ℓ (x + (kick i p - kick j p)) =
    if i = j then 2 * energy ℓ p else 0 := by
  unfold free
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, sum_eq_single i]
    · simp only [Pi.add_apply, Pi.sub_apply, kick_same, sub_self, Pi.zero_apply, add_zero]
      linarith [energy_para ℓ (x i) p]
    · intro k _ hk
      simp [hk]
    · simp
  rw [ite_eq_right hij]
  refine sum_eq_zero fun k _ ↦ ?_
  by_cases hi : k = i
  · subst k
    simp [hij]
  simp [hi, sub_eq_add_neg]

theorem grad_cross (hf : Domain ℓ f) (hg : Domain ℓ g) (i j : Fin N) (p : Wave) :
    grad ℓ (move (-kick i p) f) (move (-kick j p) g) +
    grad ℓ (move (kick j p) f) (move (kick i p) g) -
    grad ℓ f (move (kick i p - kick j p) g) -
    grad ℓ (move (kick j p - kick i p) f) g =
    if i = j then 2 * energy ℓ p * dot f g else 0 := by
  let u := kick i p
  let v := kick j p
  have h1 := grad_move_sum hf hg (-u) (-v)
  have h2 := grad_move_sum hf hg v u
  have h3 := grad_move_sum hf hg 0 (u - v)
  have h4 := grad_move_sum hf hg (v - u) 0
  simp only [sub_neg_eq_add, neg_add_eq_sub, sub_zero, zero_sub, neg_sub,
    move_zero] at h1 h3 h4
  have main := ((h1.add h2).sub h3).sub h4
  apply main.unique
  have he (x : Config N) : free ℓ (x + u) + free ℓ (x - v) - free ℓ x -
      free ℓ (x - (v - u)) = if i = j then 2 * energy ℓ p else 0 := by
    rw [show x - (v - u) = x + (u - v) by abel]
    exact free_cross ℓ x i j p
  have hd : HasSum (fun x ↦ f x * g x) (dot f g) := by
    rw [dot_eq]
    exact (product_summable hf.1 hg.1).hasSum
  by_cases h : i = j
  · rw [ite_eq_left h]
    convert hd.mul_left (2 * energy ℓ p) using 1
    ext x
    have hx := he x
    rw [ite_eq_left h] at hx
    rw [← hx, show u - v = 0 by simp [u, v, h], add_zero]
    ring
  rw [ite_eq_right h]
  convert (hasSum_zero : HasSum (fun _ : Config N ↦ (0 : ℝ)) 0) using 1
  ext x
  have hx := he x
  rw [ite_eq_right h] at hx
  linear_combination f x * g (x + (u - v)) * hx

theorem interaction_adjoint (W : Wave → ℝ) (f g : Amp N) (u : Config N) :
    interaction W (move u f) g = interaction W f (move (-u) g) := by
  simpa using interaction_move W f g u 0

theorem form_cross (hf : Domain ℓ f) (hg : Domain ℓ g) (E : ℝ) (i j : Fin N) (p : Wave) :
    shiftForm ℓ E (move (-kick i p) f) (move (-kick j p) g) +
    shiftForm ℓ E (move (kick j p) f) (move (kick i p) g) -
    shiftForm ℓ E f (move (kick i p - kick j p) g) -
    shiftForm ℓ E (move (kick j p - kick i p) f) g =
    if i = j then 2 * energy ℓ p * dot f g else 0 := by
  simp only [shiftForm, interaction_move, dot_move]
  simp only [interaction_adjoint, dot_adjoint, neg_sub,
    show -kick j p - -kick i p = kick i p - kick j p by abel]
  linarith only [grad_cross hf hg i j p]

theorem density_bilinear (hℓ : 0 < ℓ) (hf : Domain ℓ f) (hg : Domain ℓ g)
    (E : ℝ) (p : Wave) :
    shiftForm ℓ E (densityMode p f) (densityMode p g) =
      ∑ i, ∑ j, shiftForm ℓ E (move (-kick i p) f) (move (-kick j p) g) := by
  rw [shiftForm_swap, density_move p f,
    shiftForm_sum _ hℓ (hg.density p) (fun i _ ↦ hf.move _)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [shiftForm_swap, density_move p g, shiftForm_sum _ hℓ (hf.move _) (fun j _ ↦ hg.move _)]

theorem density_double (hℓ : 0 < ℓ) (hf : Domain ℓ f) (hg : Domain ℓ g)
    (E : ℝ) (p : Wave) :
    shiftForm ℓ E f (densityMode (-p) (densityMode p g)) =
      ∑ i, ∑ j, shiftForm ℓ E f (move (kick i p - kick j p) g) := by
  rw [density_pair]
  simp only [kick_neg, neg_neg]
  rw [shiftForm_sum _ hℓ hf (fun _ _ ↦ Domain.sum _ fun _ _ ↦ hg.move _)]
  exact sum_congr rfl fun i _ ↦ shiftForm_sum _ hℓ hf (fun _ _ ↦ hg.move _) _

theorem double_commutator (hℓ : 0 < ℓ) (hf : Domain ℓ f) (hg : Domain ℓ g)
    (E : ℝ) (p : Wave) :
    shiftForm ℓ E (densityMode p f) (densityMode p g) +
      shiftForm ℓ E (densityMode (-p) f) (densityMode (-p) g) -
      shiftForm ℓ E f (densityMode (-p) (densityMode p g)) -
      shiftForm ℓ E (densityMode (-p) (densityMode p f)) g =
      N * (2 * energy ℓ p * dot f g) := by
  have hn := density_bilinear hℓ hf hg E (-p)
  rw [sum_comm] at hn
  simp only [kick_neg, neg_neg] at hn
  have hd := density_double hℓ hg hf E p
  rw [sum_comm] at hd
  rw [density_bilinear hℓ hf hg, hn, density_double hℓ hf hg,
    shiftForm_swap _ _ (densityMode (-p) (densityMode p f)), hd,
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  trans ∑ _i : Fin N, 2 * energy ℓ p * dot f g
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    simp_rw [shiftForm_swap ℓ E g (move _ f), form_cross hf hg E i _ p]
    simp
  simp

variable {b : Box} {ψ : Amp b.N} {e : ℝ}

/-- Both signs included. No invariance or nondegeneracy of the eigenvector is
needed, and p may even be the zero mode. -/
theorem Eigen.pair_sum (h : Eigen b e ψ) (p : Wave) :
    shiftForm b.side e (densityMode p ψ) (densityMode p ψ) +
      shiftForm b.side e (densityMode (-p) ψ) (densityMode (-p) ψ) =
    2 * (b.N : ℝ) * CoulombBEC.energy b.side p := by
  have hd := double_commutator b.side_pos h.1 h.1 e p
  have hh := h.2.2.2 _ ((h.1.density p).density (-p)) ((h.2.1.density p).density (-p))
  rw [shiftForm_swap _ _ (densityMode (-p) (densityMode p ψ)) ψ, hh, dot_self, h.2.2.1] at hd
  linarith

end CoulombBEC
