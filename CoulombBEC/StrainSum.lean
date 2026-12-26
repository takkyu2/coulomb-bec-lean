module

public import CoulombBEC.KineticFamily

/-!
# Finite sums and localization of compatible strain jets
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {ι : Type*} {f : Amp N}
    {F G : FieldFn N} {X : Torus N}

theorem pD_congr (he : F =ᶠ[𝓝 X] G) (ℓ : ℝ) (a : Axis N) :
    pD ℓ a F =ᶠ[𝓝 X] pD ℓ a G :=
  (axisD_congr he ℓ a).mono fun _ h ↦ congrArg (fun z : ℂ ↦ (-Complex.I)*z) h

@[simp] theorem pD_zero (ℓ : ℝ) (a : Axis N) : pD ℓ a 0 = 0 := by
  rw [pD,show axisD ℓ a (0 : FieldFn N) = 0 from axisD_const _ _ _,smul_zero]

theorem AxisJet.pD_eq {a : Axis N} (h : AxisJet ℓ a F G) : pD ℓ a F = G := by
  funext X
  rw [pD,Pi.smul_apply,smul_eq_mul,axisD,(h.diff X 0).deriv,disp_zero,add_zero,
    ← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

namespace StrainJet

def combine (s : Finset ι) (v : ι → StrainJet ℓ N) : StrainJet ℓ N where
  val a := ∑ i ∈ s, (v i).val a
  d a c := ∑ i ∈ s, (v i).d a c
  dd a c k := ∑ i ∈ s, (v i).dd a c k
  ddd a c k := ∑ i ∈ s, (v i).ddd a c k
  first a c := AxisJet.sum fun i _ ↦ (v i).first a c
  second a c k := AxisJet.sum fun i _ ↦ (v i).second a c k
  third a c k := AxisJet.sum fun i _ ↦ (v i).third a c k

variable (v : StrainJet ℓ N)

theorem slope_eq (a c : Axis N) : v.d a c = pD ℓ c (v.val a) := (v.first a c).pD_eq.symm

theorem second_eq (a c k : Axis N) :
    v.dd a c k = pD ℓ k (pD ℓ c (v.val a)) := by
  rw [(v.first a c).pD_eq,(v.second a c k).pD_eq]

theorem third_eq (a c k : Axis N) :
    v.ddd a c k = pD ℓ k (pD ℓ k (pD ℓ c (v.val a))) := by
  rw [(v.first a c).pD_eq,(v.second a c k).pD_eq,(v.third a c k).pD_eq]

end StrainJet

namespace WaveFrame

variable (A : WaveFrame ℓ f)

theorem strain_zero {v : StrainJet ℓ N} (hv : ∀ a, v.val a =ᶠ[𝓝 X] 0) (a : Axis N) :
    A.kineticField v a X = 0 := by
  have h₁ (a c k) : v.dd a c k =ᶠ[𝓝 X] 0 := by
    rw [v.second_eq]
    simpa only [pD_zero] using pD_congr (pD_congr (hv a) ℓ c) ℓ k
  have h₂ (a c k) : v.ddd a c k =ᶠ[𝓝 X] 0 := by
    rw [← (v.third a c k).pD_eq]
    simpa only [pD_zero] using pD_congr (h₁ a c k) ℓ k
  simp only [kineticField,Finset.sum_apply,strainPiece,strainRow,strainLog,Pi.add_apply,Pi.sub_apply,
    Pi.mul_apply,Pi.smul_apply,fun a c k ↦ (h₁ a c k).eq_of_nhds,fun a c k ↦ (h₂ a c k).eq_of_nhds,
    Pi.zero_apply,zero_mul,smul_zero,add_zero,sub_zero,sum_const_zero]

theorem strain_sum (s : Finset ι) (v : ι → StrainJet ℓ N) (a : Axis N) (X : Torus N) :
    A.kineticField (StrainJet.combine s v) a X = ∑ i ∈ s, A.kineticField (v i) a X := by
  simp only [kineticField,Finset.sum_apply,strainPiece,strainRow,strainLog,Pi.add_apply,Pi.sub_apply,
    Pi.mul_apply,Pi.smul_apply,StrainJet.combine,sum_mul,Finset.smul_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [sum_sub_distrib,sum_add_distrib]

end WaveFrame

end CoulombBEC
