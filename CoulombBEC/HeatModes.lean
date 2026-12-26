module

public import CoulombBEC.HeatStep

/-!
# Finite Fourier heat trajectories with exact time derivative
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ}

def dampCoeff (ℓ t : ℝ) (k : Config N) := Real.exp (-t * free ℓ k)

def dampMode (ℓ : ℝ) (k : Config N) (c : ℂ) (t : ℝ) : FieldFn N :=
  ((dampCoeff ℓ t k:ℂ) * c) • (character k : FieldFn N)

def dampCut (ℓ : ℝ) (s : Finset (Config N)) (v : Config N → ℂ) (t : ℝ) : FieldFn N :=
  ∑ k ∈ s, dampMode ℓ k (v k) t

theorem laplace_character (hl : 0 < ℓ) (k : Config N) (c : ℂ) (X : Torus N) :
    boxLaplace ℓ (c • (character k : FieldFn N)) X =
      -(free ℓ k:ℂ) * (c * character k X) := by
  have hh (a : Axis N) : axisD ℓ a (axisD ℓ a (c • (character k : FieldFn N))) X =
      -(component ℓ k a:ℂ)^2 * (c * character k X) := by
    have h := BoxSmooth.phase ℓ k
    rw [h.d_scale hl,phase_d,smul_smul,h.d_scale hl,phase_d]
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination (c * (component ℓ k a:ℂ)^2 * character k X) * Complex.I_sq
  simp only [boxLaplace,Finset.sum_apply,hh,free_components,Complex.ofReal_sum,
    Complex.ofReal_pow,← sum_mul,sum_neg_distrib]

theorem dampArc (hl : 0 < ℓ) (k : Config N) (c : ℂ) : HeatArc ℓ (dampMode ℓ k c) := by
  have hc : Continuous (Function.uncurry (dampMode ℓ k c)) := by
    change Continuous (fun p : ℝ × Torus N ↦ (Real.exp (-p.1*free ℓ k):ℂ) * c * character k p.2)
    fun_prop
  have he (t) (X) : boxLaplace ℓ (dampMode ℓ k c t) X =
      -(free ℓ k:ℂ) * dampMode ℓ k c t X := laplace_character hl k _ X
  refine ⟨fun _ ↦ (BoxSmooth.phase ℓ k).scale _,hc,?_,fun s X ↦ ?_⟩
  · change Continuous (fun p : ℝ × Torus N ↦ boxLaplace ℓ (dampMode ℓ k c p.1) p.2)
    simp only [he]
    exact continuous_const.mul hc
  rw [he]
  have hh := ((((hasDerivAt_id' s).neg.mul_const (free ℓ k)).exp.ofReal_comp.mul_const
    c).mul_const (character k X))
  convert hh using 1
  · rfl
  simp only [dampMode,dampCoeff,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_one,Pi.neg_apply]
  ring

theorem laplace_sum {ι : Type*} {s : Finset ι} {G : ι → FieldFn N}
    (hg : ∀ i ∈ s, BoxSmooth ℓ (G i)) (hl : 0 < ℓ) :
    boxLaplace ℓ (∑ i ∈ s, G i) = ∑ i ∈ s, boxLaplace ℓ (G i) := by
  unfold boxLaplace
  rw [sum_comm (s:=s)]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [BoxSmooth.d_sum hg hl,BoxSmooth.d_sum (fun i hi ↦ (hg i hi).d a) hl]

theorem HeatArc.sum {ι : Type*} {s : Finset ι} {G : ι → ℝ → FieldFn N}
    (hg : ∀ i ∈ s, HeatArc ℓ (G i)) (hl : 0 < ℓ) :
    HeatArc ℓ (fun t ↦ ∑ i ∈ s, G i t) := by
  have he (t) := laplace_sum (fun i hi ↦ (hg i hi).smooth t) hl
  refine ⟨fun t ↦ BoxSmooth.sum (fun i hi ↦ (hg i hi).smooth t),?_,?_,fun t X ↦ ?_⟩
  · change Continuous (fun p : ℝ × Torus N ↦ (∑ i ∈ s, G i p.1) p.2)
    simp only [Finset.sum_apply]
    exact continuous_finsetSum s fun i hi ↦ (hg i hi).cont
  · change Continuous (fun p : ℝ × Torus N ↦ boxLaplace ℓ (∑ i ∈ s, G i p.1) p.2)
    simp only [he,Finset.sum_apply]
    exact continuous_finsetSum s fun i hi ↦ (hg i hi).laplace
  simp only [he,Finset.sum_apply]
  exact HasDerivAt.fun_sum fun i hi ↦ (hg i hi).derivative t X

theorem cutArc (hl : 0 < ℓ) (s : Finset (Config N)) (v : Config N → ℂ) :
    HeatArc ℓ (dampCut ℓ s v) :=
  HeatArc.sum (fun i _ ↦ dampArc hl i (v i)) hl

end CoulombBEC
