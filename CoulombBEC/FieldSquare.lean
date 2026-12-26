module

public import CoulombBEC.Fields
public import CoulombBEC.ForceSupport

/-!
# Resolving the sum of squared pair kernels into a diagonal and a centred field
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {b : Box} {t : Finset Wave} {c : Wave → ℝ} {P : ℝ}

def lag (t : Finset Wave) (c : Wave → ℝ) (r : Wave) :=
  ∑ p ∈ t, if r+p ∈ t then c p * c (r+p) else 0

theorem lag_abs (t : Finset Wave) (c : Wave → ℝ) (hc : ∀ q ∈ t, |c q| ≤ 1)
    (r : Wave) : |lag t c r| ≤ (t.card:ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (t.card:ℝ) = ∑ _p ∈ t, (1:ℝ) := by simp
  rw [he]
  refine sum_le_sum fun p hp ↦ ?_
  split
  · rename_i hh
    rw [abs_mul]
    exact (mul_le_mul (hc p hp) (hc _ hh) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  simp

theorem lag_sum (ht : underRadius b.side P t) (c : Wave → ℝ) (F : Wave → ℂ) :
    (∑ r ∈ waveBall b (2*P), (lag t c r:ℂ) * F r) =
    ∑ p ∈ t, ∑ q ∈ t, ((c p:ℂ) * c q) * F (q-p) := by
  simp only [lag,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  have hs : t.image (fun q ↦ q-p) ⊆ waveBall b (2*P) := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact (waveBall_mem _ _ _).mpr ((ht.diff hp hq).trans_eq (by ring))
  rw [← sum_subset hs, sum_image (fun _ _ _ _ h ↦ sub_left_inj.mp h)]
  · exact sum_congr rfl fun q hq ↦ by simp [hq]
  intro r _ hr
  have hh : r+p ∉ t := fun h ↦ hr (mem_image.mpr ⟨r+p,h,by abel⟩)
  simp [hh]

theorem kernel_square (ht : underRadius b.side P t) (c : Wave → ℝ)
    (i k : Fin N) (X : Torus N) :
    (‖kernelValue t c i k X‖^2 : ℝ) =
      (kernelValue (waveBall b (2*P)) (lag t c) i k X).re := by
  have he : (‖kernelValue t c i k X‖^2 : ℂ) =
      kernelValue (waveBall b (2*P)) (lag t c) i k X := by
    rw [← Complex.conj_mul']
    simp only [kernelValue,trigSum,map_sum,map_mul,Complex.conj_ofReal,← character_neg,
      neg_neg,sum_mul,mul_sum]
    rw [lag_sum ht c (fun r ↦ character (-transfer i k r) X)]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
    rw [transfer_sub_wave,neg_sub,sub_eq_add_neg,character_add]
    ring
  simpa only [← Complex.ofReal_pow,Complex.ofReal_re] using congrArg Complex.re he

def centredLag (b : Box) (P : ℝ) (t : Finset Wave) (c : Wave → ℝ) (i : Fin b.N) :=
  fieldValue ((waveBall b (2*P)).erase 0) (lag t c) i

theorem centredLag_eq (ht : underRadius b.side P t) (c : Wave → ℝ) (i : Fin b.N) (X : Torus b.N) :
    ∑ k, ‖kernelValue t c i k X‖^2 =
      (centredLag b P t c i X).re + b.N * lag t c 0 := by
  have h0 : 0 ∈ waveBall b (2*P) := by simp [sq_nonneg]
  have hh (k : Fin b.N) :
      kernelValue (waveBall b (2*P)) (lag t c) i k X =
      kernelValue ((waveBall b (2*P)).erase 0) (lag t c) i k X + lag t c 0 := by
    unfold kernelValue trigSum
    conv_lhs => rw [← sum_erase_add _ _ h0]
    simp [transfer]
  simp only [kernel_square ht c,hh,Complex.add_re,Complex.ofReal_re,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,centredLag,fieldValue,Complex.re_sum]

end CoulombBEC
