module

public import CoulombBEC.ParticleModel
public import CoulombBEC.PairFrequency
public import CoulombBEC.SiteShift

/-!
# Relative-coordinate kernel bound for the screened velocity
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

variable {N : ℕ} {P : ℝ} {t : Finset Wave} {c : Wave → ℝ}

theorem kernel_rel (t : Finset Wave) (c : Wave → ℝ) (i k : Fin N) {X Y : Torus N}
    (h : relativeSite i k X = relativeSite i k Y) :
    kernelValue t c i k X = kernelValue t c i k Y := by
  simp only [kernelValue,trigSum,character_neg,character_transfer,h]

theorem field_flat (t : Finset Wave) (c : Wave → ℝ) (i : Fin N) (X : Torus N) (r : Site) :
    fieldValue t c i (X+together r) = fieldValue t c i X := by
  refine sum_congr rfl fun k _ ↦ kernel_rel t c i k ?_
  rw [relativeSite,relativeSite,site_add,site_add]
  exact add_sub_add_right_eq_sub _ _ r

theorem kernel_bound (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ p ∈ t, c p^2 ≤ green b.side p) (i j : Fin b.N) (X : Torus b.N) :
    ‖kernelValue t c i j X‖ ≤ b.volume * diagonalBound P := by
  have hh (q) (hq : q ∈ t) :
      ‖(c q:ℂ)*character (-transfer i j q) X‖ ≤ 1+green b.side q := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,character_norm,mul_one]
    linarith only [hc q hq,sq_nonneg (|c q|-1),sq_abs (c q),abs_nonneg (c q)]
  refine (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  exact (add_le_add (ht.card b.side_pos hP hz) (ht.coulomb b.side_pos hP)).trans_eq
    (by unfold diagonalBound Box.volume;ring)

theorem one_change (t : Finset Wave) (c : Wave → ℝ) (i j : Fin N) (hij : i ≠ j)
    (X : Torus N) (r : Site) :
    fieldValue t c i (X+place j r) - fieldValue t c i X =
      kernelValue t c i j (X+place j r) - kernelValue t c i j X := by
  rw [fieldValue,fieldValue,← sum_sub_distrib,sum_eq_single j]
  · intro k _ h
    apply sub_eq_zero.mpr
    apply kernel_rel
    simp [relativeSite,site_add,hij,h]
  simp

end Walk

end CoulombBEC
