module

public import CoulombBEC.Symmetries
public import CoulombBEC.Operator

/-!
# Symmetric eigenstates satisfy the equation against labelled square-summable tests
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

open Filter Topology

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

theorem shift_rename (hl : 0 < ℓ) (hf : Domain ℓ f) (hg : Domain ℓ g)
    (σ : Equiv.Perm (Fin N)) (E : ℝ) :
    shiftForm ℓ E (f ∘ relabel σ) (g ∘ relabel σ) = shiftForm ℓ E f g := by
  have he {u w : Amp N} (hu : Domain ℓ u) (hw : Domain ℓ w) :
      2 * shiftForm ℓ E u w = form ℓ (u+w) - E * mass (u+w) -
        (form ℓ u - E*mass u) - (form ℓ w - E*mass w) := by
    rw [← shiftForm_diag,← shiftForm_diag,← shiftForm_diag,
      shiftForm_add hl (hu.add hw) hu hw,shiftForm_swap _ _ _ u,
      shiftForm_swap _ _ (u+w) w,shiftForm_add hl hu hu hw,shiftForm_add hl hw hu hw,
      shiftForm_swap _ _ w u]
    ring
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [he (hf.rename σ) (hg.rename σ),he hf hg]
  rw [show f ∘ relabel σ + g ∘ relabel σ = (f + g) ∘ relabel σ by rfl]
  simp only [form_rename,mass_rename]

variable {b : Box} {ψ φ : Amp b.N} {E : ℝ}

theorem Eigen.labelled (h : Eigen b E ψ) (hg : Domain b.side φ) :
    shiftForm b.side E ψ φ = 0 := by
  classical
  let s := (univ : Finset (Equiv.Perm (Fin b.N)))
  let f (σ : Equiv.Perm (Fin b.N)) := φ ∘ relabel σ
  have hd (σ) (_ : σ ∈ s) : Domain b.side (f σ) := hg.rename σ
  have hb : Boson (∑ σ ∈ s, f σ) := by
    intro τ x
    rw [Finset.sum_apply,Finset.sum_apply]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ f σ x)
  have he := h.2.2.2 _ (Domain.sum s hd) hb
  rw [shiftForm_sum s b.side_pos h.1 hd] at he
  have hh (σ) : shiftForm b.side E ψ (f σ) = shiftForm b.side E ψ φ := by
    have hx := shift_rename b.side_pos h.1 hg σ E
    rw [show ψ ∘ relabel σ = ψ from funext (h.2.1 σ)] at hx
    exact hx
  have hn : 0 < s.card := card_pos.mpr ⟨1,mem_univ _⟩
  simp only [hh,sum_const,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

theorem Eigen.labelled_strong (h : Eigen b E ψ) (hφ : Square φ) :
    shiftForm b.side E ψ φ = 0 := by
  have ht := ((dot_testCut h.regular.lap hφ b.side).add
    (interaction_testCut h.regular hφ)).sub ((dot_testCut h.1.square hφ b.side).const_mul E)
  simp_rw [← grad_eq] at ht
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n ↦
    (h.labelled (testCut_domain b.side_pos n φ)).symm)

end CoulombBEC
