module

public import CoulombBEC.Positivity
public import CoulombBEC.Eigen

/-!
# Simplicity of the bottom in the unrestricted Fourier domain
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {E : ℝ} {f g : Amp b.N}

theorem Bottom.nonneg (h : Bottom b E) (hd : Domain b.side f) :
    0 ≤ shiftForm b.side E f f := by
  rw [shiftForm_diag]
  exact sub_nonneg.mpr (h _ hd)

theorem Bottom.stationary (h : Bottom b E) (hf : Minimizes b E f) (hg : Domain b.side g) :
    shiftForm b.side E f g = 0 := by
  refine variational_zero b.side_pos hf.1 hg ?_ (fun t ↦ h.nonneg (hg.add (hf.1.scalar t)))
  rw [shiftForm_diag,hf.2,sub_self]

theorem Bottom.subtract (h : Bottom b E) (hf : Minimizes b E f) (hg : Minimizes b E g) (c : ℝ) :
    Minimizes b E (f - c • g) := by
  have hd := hf.1.sub (hg.1.scalar c)
  refine ⟨hd, sub_eq_zero.mp ?_⟩
  rw [← shiftForm_diag, shiftForm_sub b.side_pos hd hf.1 (hg.1.scalar c),shiftForm_mul,
    shiftForm_swap _ _ _ f, shiftForm_swap _ _ _ g, h.stationary hf hd, h.stationary hg hd]
  ring

theorem Bottom.unique_at_zero (h : Bottom b E) (hf : Minimizes b E f) (hg : Minimizes b E g)
    (he : f 0 = g 0) : f = g := by
  have hd := h.vanish (h.subtract hf hg 1) (by simp [he])
  simpa using sub_eq_zero.mp hd

theorem Bottom.simple (h : Bottom b E) (hf : Minimizes b E f) (hg : Minimizes b E g)
    (hg0 : g ≠ 0) : f = (f 0 / g 0) • g := by
  have hn := mt (h.vanish hg) hg0
  exact sub_eq_zero.mp (h.vanish (h.subtract hf hg _) (by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]))

end CoulombBEC
