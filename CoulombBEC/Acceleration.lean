module

public import CoulombBEC.ForceLimit
public import CoulombBEC.KineticMoment
public import CoulombBEC.Moments
public import CoulombBEC.Spread

/-!
# Weak acceleration of the density for the unsmoothed point Hamiltonian
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {b : Box} {ψ φ : Amp b.N} {S : Set (Amp b.N)}

theorem jet_stress (hf : Regular ℓ f) (hg : Domain ℓ g) (i : Fin N) (p : Wave) :
    (∑' x : Config N, (velocity ℓ p (x i)^2 - energy ℓ p^2) * f x * g (x + kick i p)) =
    grad ℓ (jet ℓ i p f) g + grad ℓ f (jet ℓ i (-p) g) -
      energy ℓ p ^ 2 * dot g (move (-kick i p) f) := by
  rw [dot_swap,dot_adjoint,neg_neg,dot_eq]
  have hh := (product_summable hf.domain.1 (hg.move (kick i p)).1).hasSum
  refine HasSum.tsum_eq ?_
  refine ((grad_jet hf hg i p).sub (hh.mul_left (energy ℓ p ^ 2))).congr_fun fun x ↦ ?_
  unfold move
  ring

theorem stress_eq (hf : Regular ℓ f) (hg : Domain ℓ g) (p : Wave) :
    kineticStress ℓ p f g = grad ℓ (current ℓ p f) g + grad ℓ f (current ℓ (-p) g) -
      energy ℓ p ^ 2 * dot g (densityMode p f) := by
  rw [kineticStress,current,current,grad_swap,grad_sum _ hg (fun i _ ↦ hf.jet i p),
    grad_eq ℓ f,Square.dot_sum _ hf.lap (fun i _ ↦ hg.jet i (-p)),
    density_move,dot_sum _ hg (fun i _ ↦ hf.domain.move _),
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [jet_stress hf hg,grad_swap _ g,grad_eq ℓ f]

theorem Ground.acceleration (h : Ground b ψ) (hg : Domain b.side φ) (hb : Boson φ)
    (p : Wave) :
    shiftForm b.side (form b.side ψ) (current b.side p ψ) φ =
      energy b.side p ^ 2 * dot φ (densityMode p ψ) + kineticStress b.side p ψ φ +
      forceForm b p ψ φ := by
  have hv := h.eigen.strong (hg.current (-p)) (hb.current b.side (-p))
  rw [shiftForm] at hv
  rw [shiftForm,current_adjoint h.1 hg,stress_eq h.eigen.regular hg,forceForm]
  linarith only [hv]

theorem Ground.acceleration_line (h : Ground b ψ) (hc : Family b S)
    (p : Wave) (i : S) :
    (gap b ψ i.val ^ 2 - peak b.side p ^ 2) * dot i.val (densityMode p ψ) =
    kineticStress b.side p ψ i.val + forceForm b p ψ i.val - dot i.val (densityMode p ψ) := by
  have hi := hc.eigen i
  have he := h.acceleration hi.1 hi.2.1 p
  rw [shiftForm_swap,hi.pairing _ _ (h.eigen.regular.current p) (h.2.1.current _ _),
    current_coefficient h hc] at he
  rw [peak_sq]
  unfold gap at *
  linarith only [he]

end CoulombBEC
