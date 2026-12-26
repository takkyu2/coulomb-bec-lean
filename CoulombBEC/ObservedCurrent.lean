module

public import CoulombBEC.FieldCurrent

/-!
# The current tested against a nonlinear function of the empirical field
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {b : Box} {ψ v : Amp b.N} {F V : FieldFn b.N} {dV : Axis b.N → FieldFn b.N}

theorem pairing_trig {ι : Type*} (s : Finset ι) (u : ι → Config N) (c : ι → ℝ)
    {F U : FieldFn N} (hF : MemLp F 2 volume) (hU : Continuous U) :
    pairing F U (trigSum s u c) =
    ∑ j ∈ s, c j * pairing F U (fun X ↦ character (-u j) X) := by
  simp only [← pairing_scale]
  unfold pairing
  simp only [trigSum,mul_sum,Complex.re_sum]
  refine expect_sum hF (f := fun j X ↦ (conj (U X) * ((c j:ℂ)*character (-u j) X)).re)
    s (fun j _ ↦ ?_)
  have hk : Continuous (fun X ↦ conj (U X)) := hU.star
  exact Complex.continuous_re.comp (hk.mul (continuous_const.mul (character _).continuous))

def switched (ℓ : ℝ) (c : Wave → ℝ) (p : Wave) := c p / peak ℓ p

def oscillatorLoad (ℓ : ℝ) (t : Finset Wave) (c : Wave → ℝ) :=
  ∑ p ∈ t, switched ℓ c p * energy ℓ p

def taggedCurrent (ℓ : ℝ) (t : Finset Wave) (c : Wave → ℝ) (f : Amp N) (i : Fin N) :=
  ∑ p ∈ t, switched ℓ c p • move (kick i p) (current ℓ p f)

theorem Ground.tagged_current_sum (h : Ground b ψ) (hF : RealWave F ψ)
    (hv : Observable b.side V dV) (hv' : RealWave (fun X ↦ V X * F X) v)
    (t : Finset Wave) (c : Wave → ℝ) (i : Fin b.N) :
    dot v (taggedCurrent b.side t c ψ i) =
      oscillatorLoad b.side t c * pairing F V (fun _ ↦ 1) -
      ∑ a : Fin 3, ∑ k, pairing F (dV (k,a))
        (kernelValue t (waveD b.side a (switched b.side c)) i k) := by
  have hvd : Domain b.side v := by
    obtain ⟨w,hw,hW⟩ := hv.real_wave h.1 hF
    exact hW.unique hv' ▸ hw
  rw [taggedCurrent,dot_sum _ hvd (fun p _ ↦ ((h.eigen.regular.current p).move _).scalar _)]
  simp only [dot_mul,h.tagged_current hF hv hv',mul_sub,sum_sub_distrib,oscillatorLoad,
    sum_mul,mul_assoc, mul_sum,kernelValue,fun a k ↦ pairing_trig t (transfer i k)
      (waveD b.side a (switched b.side c)) hF.lp (hv.cont.2 (k,a)),waveD]
  congr 1
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]

end CoulombBEC
