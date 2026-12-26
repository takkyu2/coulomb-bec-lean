module

public import CoulombBEC.Dominated

/-!
# Weak integration by parts for the square of a pure imaginary logarithmic derivative
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {L : ShiftLine N} {F G H U : FieldFn N}
    {A B : ℝ → FieldFn N}
variable {P Q Z Y : FieldFn N}

theorem Transverse.tilt_ibp (h : Transverse F G)
    (hf : Derivative L F P) (hg : Derivative L G Q) (hz : Derivative L Z Y)
    {t : ℝ} (ht : 0 < t) :
    wavePair Y (fun X ↦ quotientField F G t X * G X) =
      wavePair (fun X ↦ conj (quotientField F G t X) * Z X)
        (fun X ↦ Q X + Q X - (quotientField F G t X * P X +
          quotientField F G t X * (t:ℂ) * Q X)) := by
  obtain ⟨hu,he⟩ := h.quot ht
  rw [hz.ibp ((hf.shear hg (t:ℂ)).quadratic hg hu he)]
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  simp only [map_mul,Complex.conj_conj]
  ring

theorem Transverse.quadratic_ibp (h : Transverse F G)
    (hf : Derivative L F P) (hg : Derivative L G Q) (hz : Derivative L Z Y)
    (hgg : MemLp (fun X ↦ G X / F X * G X) 2 volume)
    (hgp : MemLp (fun X ↦ G X / F X * P X) 2 volume)
    (hgz : MemLp (fun X ↦ G X / F X * Z X) 2 volume) :
    wavePair Y (fun X ↦ G X / F X * G X) =
      wavePair (fun X ↦ -(G X / F X * Z X))
        (fun X ↦ Q X + Q X - G X / F X * P X) := by
  have hm := h.adjoint hz.1 hgz
  have hq := Strong.fixed hg.2.lim
  have ht := hm.pair ((hq.add hq).sub ((h.multiply hf.2.lim hgp).add (h.small hg.2.lim)))
  simp only [add_zero] at ht
  apply tendsto_nhds_unique ((Strong.fixed hz.2.lim).pair (h.multiply hg.1 hgg))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.tilt_ibp hf hg hz ht).symm

theorem wavePair_left_sub (hf : MemLp F 2 volume) (hg : MemLp G 2 volume)
    (hu : MemLp U 2 volume) :
    wavePair (fun X ↦ F X - G X) U = wavePair F U - wavePair G U := by
  unfold wavePair
  simp only [map_sub,sub_mul]
  exact integral_sub ((conjugate_lp hf).integrable_mul hu) ((conjugate_lp hg).integrable_mul hu)

theorem Transverse.relative_ibp (h : Transverse F G)
    (hf : Derivative L F P) (hg : Derivative L G Q) (hz : Derivative L Z Y)
    (hgg : MemLp (fun X ↦ G X / F X * G X) 2 volume)
    (hgp : MemLp (fun X ↦ G X / F X * P X) 2 volume)
    (hgz : MemLp (fun X ↦ G X / F X * Z X) 2 volume)
    (hpz : MemLp (fun X ↦ P X / F X * Z X) 2 volume)
    (hp : ∀ᵐ X, conj (P X) = -P X) :
    wavePair (relativeGrad F Z P Y) (fun X ↦ G X / F X * G X) =
      -2 * wavePair (fun X ↦ G X / F X * Z X) Q := by
  unfold relativeGrad
  rw [wavePair_left_sub hz.2.lim hpz hgg,h.quadratic_ibp hf hg hz hgg hgp hgz]
  let R := fun X ↦ G X / F X * Z X
  have hi : Integrable (fun X ↦ conj (R X) * Q X) volume :=
    (conjugate_lp hgz).integrable_mul hg.2.lim
  have hk : Integrable (fun X ↦ conj (P X / F X * Z X) * (G X / F X * G X)) volume :=
    (conjugate_lp hpz).integrable_mul hgg
  rw [sub_eq_iff_eq_add,wavePair,wavePair,wavePair,← integral_const_mul]
  erw [← integral_add (hi.const_mul (-2)) hk]
  refine integral_congr_ae ?_
  filter_upwards [hp,h.re,h.im] with X hx hy hz'
  simp only [R,map_neg,map_mul,map_div₀,hx,hy,hz']
  ring

end CoulombBEC
