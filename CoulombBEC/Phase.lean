module

public import CoulombBEC.Rest

/-!
# All normalized complex ground states differ only by a global phase
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {u : State b.N}

theorem ComplexGround.energy_eq (hu : ComplexGround b u) (h : Ground b ψ) :
    complexForm b.side u = form b.side ψ := by
  apply le_antisymm
  · simpa only [h.2.2.1,mul_one] using hu.components.2.2 _ h.1 h.2.1
  · have ha := add_le_add (h.bottom _ hu.1.1) (h.bottom _ hu.1.2.1)
    rw [← mul_add,← complexMass,hu.2.1,mul_one] at ha
    exact ha

theorem ComplexGround.coefficients (hu : ComplexGround b u) (h : Ground b ψ) :
    ∃ a c : ℝ, a^2+c^2 = 1 ∧ realPart u = a • ψ ∧ imagPart u = c • ψ := by
  have hr : Minimizes b (form b.side ψ) (realPart u) :=
    ⟨hu.1.1,by rw [hu.components.1,hu.energy_eq h]⟩
  have hi : Minimizes b (form b.side ψ) (imagPart u) :=
    ⟨hu.1.2.1,by rw [hu.components.2.1,hu.energy_eq h]⟩
  have ar := h.bottom.simple hr h.minimizes h.nonzero
  have ai := h.bottom.simple hi h.minimizes h.nonzero
  refine ⟨_,_,?_,ar,ai⟩
  have hm := hu.2.1
  rw [complexMass,ar,ai,mass_scale,mass_scale,h.2.2.1,mul_one,mul_one] at hm
  exact hm

theorem ComplexGround.phase (hu : ComplexGround b u) (h : Ground b ψ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, u x = z * (ψ x : ℂ) := by
  obtain ⟨a,c,hac,ha,hc⟩ := hu.coefficients h
  refine ⟨⟨a,c⟩,?_,fun x ↦ ?_⟩
  · have ht : ‖(⟨a,c⟩:ℂ)‖^2 = 1 := (complex_sq_re_im _).trans hac
    nlinarith [norm_nonneg (⟨a,c⟩:ℂ)]
  · apply Complex.ext
    · simpa [realPart] using congrFun ha x
    · simpa [imagPart] using congrFun hc x

theorem ComplexGround.q_eq (hu : ComplexGround b u) (h : Ground b ψ) :
    complexQ u = qZero ψ := by
  obtain ⟨a,c,hac,ha,hc⟩ := hu.coefficients h
  rw [complexQ,ha,hc,qZero_scale,qZero_scale,← add_mul,hac,one_mul]

end CoulombBEC
