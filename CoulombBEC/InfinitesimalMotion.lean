module

public import CoulombBEC.VelocityModel
public import CoulombBEC.GaugeDerivative
public import CoulombBEC.Displacement
public import CoulombBEC.Drift

/-!
# Strong coordinate derivative around the untruncated velocity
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

def raw (b : Box) (t : Finset Wave) (c : Wave → ℝ) : Vec b :=
  fun i X ↦ velo b (fieldValue t c i X)

theorem valid_raw (hF : RealWave F ψ) (t : Finset Wave) (c : Wave → ℝ) :
    Valid b (times b (raw b t c) F) := by
  intro i
  have hx := (hF.tagged t c i).lp.const_mul (Complex.I * ((b.N:ℝ)⁻¹:ℝ))
  change MemLp (fun X ↦ velo b (fieldValue t c i X) * F X) 2 volume
  simpa only [velo,mul_assoc] using hx

theorem raw_limit (hF : RealWave F ψ) (hf : Domain b.side ψ)
    (t : Finset Wave) (c : Wave → ℝ) (a : Fin 3) (i : Fin b.N) :
    Tendsto (fun x : ℝ ↦ normSq (residue b F (axisShift b.side x a)
      ((x:ℂ) • raw b t c) i) / x^2) (𝓝[>] 0)
      (𝓝 (mass (momentum b.side (i,a) ψ - (b.N:ℝ)⁻¹ • taggedField t c ψ i))) := by
  have hg := (hF.tagged t c i).mul_scale (b.N:ℝ)⁻¹
  refine (covDiff_limit hF hg hf hg.square (i,a)).congr' ?_
  filter_upwards with x
  congr 2
  funext X
  simp only [residue,Pi.sub_apply,step,increment,translateAt,place_axis,times,Pi.smul_apply,
    smul_eq_mul,raw,velo,covDiff]
  ring

theorem raw_sum (hF : RealWave F ψ) (hf : Domain b.side ψ)
    (t : Finset Wave) (c : Wave → ℝ) (a : Fin 3) :
    Tendsto (fun x : ℝ ↦ (∑ i, normSq (residue b F (axisShift b.side x a)
      ((x:ℂ) • raw b t c) i)) / x^2) (𝓝[>] 0)
      (𝓝 (∑ i, mass (momentum b.side (i,a) ψ - (b.N:ℝ)⁻¹ • taggedField t c ψ i))) := by
  simp only [sum_div]
  exact tendsto_finsetSum univ fun i _ ↦ raw_limit hF hf t c a i

end Walk

end CoulombBEC
