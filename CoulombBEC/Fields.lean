module

public import CoulombBEC.ObservedForm
public import CoulombBEC.FieldGradient

/-!
# Position expressions for the density and the field at a particle
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F : FieldFn N} {f : Amp N} {ι : Type*}

theorem RealWave.sum (s : Finset ι) {U : ι → FieldFn N} {u : ι → Amp N}
    (h : ∀ i ∈ s, RealWave (U i) (u i)) :
    RealWave (fun X ↦ ∑ i ∈ s, U i X) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨memLp_const _,fun k ↦ by simp [fc]⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

def trigSum (s : Finset ι) (u : ι → Config N) (c : ι → ℝ) : FieldFn N :=
  fun X ↦ ∑ j ∈ s, (c j:ℂ) * character (-u j) X

theorem trig_observable (ℓ : ℝ) (s : Finset ι) (u : ι → Config N) (c : ι → ℝ) :
    Observable ℓ (trigSum s u c) (fun a ↦ trigSum s u (fun j ↦ c j * component ℓ (u j) a)) := by
  apply (Observable.sum s fun j _ ↦ (Observable.phase (ℓ := ℓ) (u j)).scale (c j)).congr
  · exact fun _ ↦ rfl
  · intro a X
    simp only [trigSum,Complex.ofReal_mul,mul_assoc]

theorem RealWave.probe (h : RealWave F f) (s : Finset ι) (u : ι → Config N) (c : ι → ℝ) :
    RealWave (fun X ↦ trigSum s u c X * F X) (probe s u c f) := by
  simp only [trigSum,sum_mul]
  exact RealWave.sum s fun i _ ↦ (h.move (u i)).mul_scale (c i)

def kernelValue (t : Finset Wave) (c : Wave → ℝ) (i k : Fin N) :=
  trigSum t (transfer i k) c

def fieldValue (t : Finset Wave) (c : Wave → ℝ) (i : Fin N) : FieldFn N :=
  fun X ↦ ∑ k, kernelValue t c i k X

def fieldDerivative (ℓ : ℝ) (t : Finset Wave) (c : Wave → ℝ) (i : Fin N) (a : Axis N) :
    FieldFn N := fun X ↦
  (if a.1 = i then fieldValue t (waveD ℓ a.2 c) i X else 0) -
    kernelValue t (waveD ℓ a.2 c) i a.1 X

theorem RealWave.tagged (h : RealWave F f) (t : Finset Wave) (c : Wave → ℝ) (i : Fin N) :
    RealWave (fun X ↦ fieldValue t c i X * F X) (taggedField t c f i) := by
  rw [taggedField_pair]
  simp only [fieldValue,sum_mul]
  exact RealWave.sum univ fun j _ ↦ h.probe t (transfer i j) c

theorem field_observable (ℓ : ℝ) (t : Finset Wave) (c : Wave → ℝ) (i : Fin N) :
    Observable ℓ (fieldValue t c i) (fieldDerivative ℓ t c i) := by
  apply (Observable.sum univ fun j _ ↦ trig_observable ℓ t (transfer i j) c).congr
  · exact fun _ ↦ rfl
  rintro ⟨k,a⟩ X
  simp only [trigSum,transfer_component,mul_sub,Complex.ofReal_sub,sub_mul,
    sum_sub_distrib,fieldDerivative,fieldValue,kernelValue,waveD]
  congr 1
  · by_cases h : k = i <;> simp [h]
  rw [sum_eq_single_of_mem k (mem_univ k)]
  · simp
  intro j _ hj
  simp [Ne.symm hj]

def densityValue (p : Wave) : FieldFn N := fun X ↦ ∑ i, character (kick i p) X

def densityDeriv (ℓ : ℝ) (p : Wave) (a : Axis N) : FieldFn N :=
  fun X ↦ -((p a.2:ℂ) * mesh ℓ) * character (kick a.1 p) X

theorem density_observable (N : ℕ) (ℓ : ℝ) (p : Wave) :
    Observable ℓ (densityValue (N := N) p) (densityDeriv ℓ p) := by
  apply (Observable.sum univ fun i _ ↦ Observable.phase (ℓ := ℓ) (-kick (N := N) i p)).congr
  · simp [densityValue]
  rintro ⟨k,a⟩ X
  rw [sum_eq_single_of_mem k (mem_univ k)]
  · simp [densityDeriv,component]
  intro j _ hj
  simp [component,Ne.symm hj]

theorem RealWave.density (h : RealWave F f) (p : Wave) :
    RealWave (fun X ↦ densityValue p X * F X) (densityMode p f) := by
  rw [density_move]
  simp only [densityValue,sum_mul]
  exact RealWave.sum univ fun i _ ↦ by simpa only [neg_neg] using h.move (-kick i p)

end CoulombBEC
