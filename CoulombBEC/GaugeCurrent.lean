module

public import CoulombBEC.GaugeForm

/-!
# Current pairing and variational control from the unrestricted labelled ground state
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {f g : Amp N} {v w : Axis N → Amp N}

def gaugeCurrent (ℓ : ℝ) (f g : Amp N) (v w : Axis N → Amp N) :=
  ∑ i, (dot (momentum ℓ i f) (v i) + dot (momentum ℓ i g) (w i))

def gaugeMass (v : Axis N → Amp N) := ∑ i, mass (v i)

theorem Square.mass_sub (hf : Square f) (hg : Square g) :
    mass (f - g) = mass f - 2 * dot f g + mass g := by
  rw [← dot_self,Square.dot_sub (hf.sub hg) hf hg,dot_swap (f - g) f,dot_swap (f - g) g,
    Square.dot_sub hf hf hg,Square.dot_sub hg hf hg,dot_self,dot_self,dot_swap g f]
  ring

theorem Domain.momentum_mass (hf : Domain ℓ f) :
    ∑ i, mass (momentum ℓ i f) = kinetic ℓ f := by
  unfold mass kinetic
  rw [← Summable.tsum_finsetSum (fun i (_ : i ∈ univ) ↦
    show Summable (fun x ↦ momentum ℓ i f x ^ 2) from hf.momentum_sq i)]
  exact tsum_congr fun x ↦ by simp only [momentum,mul_pow,← sum_mul,← free_components]

theorem gaugeCost_eq (hf : Domain ℓ f) (hg : Domain ℓ g)
    (hv : ∀ i, Square (v i)) (hw : ∀ i, Square (w i)) :
    gaugeCost ℓ f g v w = kinetic ℓ f + kinetic ℓ g - 2 * gaugeCurrent ℓ f g v w +
      gaugeMass v + gaugeMass w := by
  simp only [gaugeCost,gaugeCurrent,gaugeMass,fun i ↦ (hf.momentum_sq i).mass_sub (hv i),
    fun i ↦ (hg.momentum_sq i).mass_sub (hw i),sum_add_distrib,sum_sub_distrib,
    ← mul_sum,hf.momentum_mass,hg.momentum_mass]
  ring

variable {b : Box} {ψ z : Amp b.N} {u a : Axis b.N → Amp b.N}
    {F G : FieldFn b.N} {U : Axis b.N → FieldFn b.N}

theorem Bottom.gauge (h : Bottom b E) (hf : Domain b.side ψ) (hg : Domain b.side z)
    (hF : RealWave F ψ) (hG : RealWave G z) (hu : ∀ i, ∃ C : ℝ, ∀ X, ‖U i X‖ ≤ C)
    (hv : ∀ i, Square (u i)) (hw : ∀ i, Square (a i))
    (hV : ∀ i, RealWave (fun X ↦ conj (U i X) * G X) (u i))
    (hW : ∀ i, RealWave (fun X ↦ U i X * F X) (a i)) :
    2 * gaugeCurrent b.side ψ z u a ≤ shiftForm b.side E ψ ψ + shiftForm b.side E z z +
      gaugeMass u + gaugeMass a := by
  obtain ⟨hs,ht⟩ := radial_energy hf hg hF hG hu hv hw hV hW
  have he := h.position hs
  rw [radial_mass hF.lp hG.lp,hF.mass_eq,hG.mass_eq,positionForm,
    potential_split b.side_pos hs (hF.finiteEnergy hf) (hG.finiteEnergy hg)
      (radial_norm_sq F G),hF.potential,hG.potential] at he
  rw [gaugeCost_eq hf hg hv hw] at ht
  rw [shiftForm_diag,shiftForm_diag,form,form]
  linarith only [he,ht]

theorem momentum_scale (ℓ : ℝ) (i : Axis N) (s : ℝ) (f : Amp N) :
    momentum ℓ i (s • f) = s • momentum ℓ i f := by
  ext x
  simp only [momentum,Pi.smul_apply,smul_eq_mul]
  ring

theorem gauge_mass_scale (v : Axis N → Amp N) (s : ℝ) :
    gaugeMass (fun i ↦ s • v i) = s^2 * gaugeMass v := by
  simp only [gaugeMass,mass_scale,mul_sum]

theorem gauge_current_scale (ℓ : ℝ) (f g : Amp N) (v w : Axis N → Amp N) (s : ℝ) :
    gaugeCurrent ℓ f (s • g) (fun i ↦ s^2 • v i) (fun i ↦ s • w i) =
      s^2 * gaugeCurrent ℓ f g v w := by
  unfold gaugeCurrent
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [momentum_scale,dot_mul,dot_mul,dot_swap (s • _),dot_mul,dot_swap (w i)]
  ring

end CoulombBEC
