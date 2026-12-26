module

public import CoulombBEC.RelativeTrace
public import CoulombBEC.SpectralDual

/-!
# Linearity of the regular terms on arbitrary finite spectral superpositions
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {S : Set (Amp b.N)} {ψ u : Amp b.N}

theorem Family.moved_super (hs : Family b S) (s : Finset S) (c : S → ℝ)
    (k : Config b.N) (hu : Square u) :
    dot (move k (superpose s c)) u = ∑ a ∈ s, c a * dot (move k a.val) u := by
  have he : move k (superpose s c) = ∑ a ∈ s, c a • move k a.val := by
    funext x
    simp only [move,superpose,Finset.sum_apply,Pi.smul_apply]
  rw [he,dot_swap,Square.dot_sum _ hu (fun a _ ↦ ((hs.eigen a).1.move k).square.scalar (c a))]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [dot_mul,dot_swap]

theorem Family.long_super (hs : Family b S) (s : Finset S) (c : S → ℝ)
    (i : Fin b.N) (p : Wave) (hu : Square u) :
    dot (move (kick i p) (longitudinal b.side i p (superpose s c))) u =
      ∑ a ∈ s, c a * dot (move (kick i p) (longitudinal b.side i p a.val)) u := by
  have he : move (kick i p) (longitudinal b.side i p (superpose s c)) =
      ∑ a ∈ s, c a • move (kick i p) (longitudinal b.side i p a.val) := by
    funext x
    simp only [move,longitudinal_eq,superpose,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun a _ ↦ mul_left_comm _ _ _
  rw [he,dot_swap,Square.dot_sum _ hu (fun a _ ↦
    (((hs.eigen a).regular.parallel i p).move (kick i p)).square.scalar (c a))]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [dot_mul,dot_swap]

theorem Family.kinetic_super (hs : Family b S) (hf : Regular b.side ψ)
    (s : Finset S) (c : S → ℝ) (p : Wave) :
    kineticBracket b.side p ψ (superpose s c) = ∑ a ∈ s, c a * kineticBracket b.side p ψ a.val := by
  simp only [kineticBracket,mul_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun i _ ↦ hs.long_super s c i p ?_
  exact (((hf.parallel i p).long_sq i p).scalar _).add ((hf.domain.long_sq i p).scalar _)

theorem Family.regular_super (hs : Family b S) (hf : Regular b.side ψ)
    (s : Finset S) (c : S → ℝ) (p : Wave) (P : ℝ) :
    regularBracket b P p ψ (superpose s c) = ∑ a ∈ s, c a * regularBracket b P p ψ a.val := by
  simp only [regularBracket,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm (s := s)]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [stressTrace,mul_add,sum_add_distrib]
  rw [hs.long_super s c i p (hf.domain.tagged _ _ _).square,
    hs.moved_super s c _ (((hf.parallel i p).tagged _ _ _).square)]

end CoulombBEC
