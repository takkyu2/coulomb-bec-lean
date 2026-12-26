module

public import CoulombBEC.Eigen

/-!
# Shifts of labelled momenta and density adjoints
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

theorem Domain.move (hf : Domain ℓ f) (u : Config N) : Domain ℓ (move u f) := hf.shift u

theorem move_move (u v : Config N) (f : Amp N) : move u (move v f) = move (u + v) f := by
  ext x
  simp only [move, add_assoc]

@[simp] theorem move_zero (f : Amp N) : move 0 f = f := by ext x; simp [move]

theorem corr_move (f g : Amp N) (u v w : Config N) :
    corr (move u f) (move v g) w = corr f (move (v - u) g) w := by
  unfold corr move
  rw [← tsum_shift (fun x ↦ f (x + u) * g (x + w + v)) (-u)]
  refine tsum_congr fun x ↦ ?_
  congr 2 <;> abel

theorem dot_move (f g : Amp N) (u v : Config N) :
    dot (move u f) (move v g) = dot f (move (v - u) g) := corr_move f g u v 0

theorem dot_adjoint (f g : Amp N) (u : Config N) :
    dot (move u f) g = dot f (move (-u) g) := by simpa using dot_move f g u 0

theorem interaction_move (W : Wave → ℝ) (f g : Amp N) (u v : Config N) :
    interaction W (move u f) (move v g) = interaction W f (move (v - u) g) := by
  simp only [interaction, pairs, corr_move]

theorem grad_move_sum (hf : Domain ℓ f) (hg : Domain ℓ g) (u v : Config N) :
    HasSum (fun x ↦ free ℓ (x - u) * (f x * g (x + (v - u))))
      (grad ℓ (move u f) (move v g)) := by
  have hh := (Equiv.addRight (-u)).hasSum_iff.mpr ((hf.move u).grad_sum (hg.move v)).hasSum
  unfold grad
  convert hh using 1
  ext x
  simp only [Equiv.coe_addRight, Function.comp_apply, move, sub_eq_add_neg, neg_add_cancel_right]
  congr 3
  abel

theorem kick_comp (σ : Equiv.Perm (Fin N)) (i : Fin N) (p : Wave) :
    kick (σ i) p ∘ σ = kick i p := by
  ext j
  by_cases h : j = i
  · simp [h]
  simp only [Function.comp_apply, kick_other (σ.injective.ne h), kick_other h]

theorem Boson.density (hf : Boson f) (p : Wave) : Boson (densityMode p f) := by
  intro σ x
  rw [densityMode, densityMode, ← Equiv.sum_comp σ (fun i ↦ f (x - kick i p))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← kick_comp σ i p, ← hf σ (x - kick (σ i) p)]
  rfl

theorem density_move (p : Wave) (f : Amp N) :
    densityMode p f = ∑ i, move (-kick i p) f := by
  ext x
  rw [Finset.sum_apply]
  simp only [densityMode, move, sub_eq_add_neg]

theorem density_adjoint (hf : Domain ℓ f) (hg : Domain ℓ g) (p : Wave) :
    dot (densityMode p f) g = dot f (densityMode (-p) g) := by
  rw [density_move, density_move, dot_swap, dot_sum _ hg (fun i _ ↦ hf.move _),
    dot_sum _ hf (fun i _ ↦ hg.move _)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [dot_swap, dot_adjoint, kick_neg]

theorem density_pair (p q : Wave) (f : Amp N) :
    densityMode p (densityMode q f) = ∑ i, ∑ j, move (-kick i p - kick j q) f := by
  ext x
  rw [Finset.sum_apply]
  simp only [densityMode, Finset.sum_apply, move, sub_eq_add_neg, add_assoc]

theorem density_comm (p q : Wave) (f : Amp N) :
    densityMode p (densityMode q f) = densityMode q (densityMode p f) := by
  rw [density_pair, density_pair, sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  congr 1
  abel

theorem structure_neg (hf : Domain ℓ f) (p : Wave) :
    structureFactor (-p) f = structureFactor p f := by
  rw [structureFactor, structureFactor, ← dot_self, ← dot_self,
    density_adjoint hf (hf.density _), density_adjoint hf (hf.density _), neg_neg,
    density_comm p]

end CoulombBEC
