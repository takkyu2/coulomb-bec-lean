module

public import CoulombBEC.ShrinkingMatrix
public import CoulombBEC.TransportCorrection

/-!
# Second-order commutator errors vanish for moving jets with bounded first two derivatives
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ z : Amp b.N}

structure UniformJet {N : ℕ} {ℓ : ℝ} (v : ℝ → StrainJet ℓ N) : Prop where
  val : ∀ a, UniformWeight fun ε ↦ (v ε).val a
  d : ∀ a c, UniformWeight fun ε ↦ (v ε).d a c
  dd : ∀ a c k, UniformWeight fun ε ↦ (v ε).dd a c k

theorem finite_zero {ι : Type*} [Fintype ι] {u : ι → ℝ → ℂ}
    (h : ∀ i, Tendsto (u i) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ ∑ i, u i ε) (𝓝[>] 0) (𝓝 0) := by
  simpa only [sum_const_zero] using tendsto_finsetSum univ (fun i _ ↦ h i)

namespace WaveFrame

variable (A : WaveFrame b.side ψ) (B : WaveFrame b.side z) {v : ℝ → StrainJet b.side b.N}

theorem tiny_first (h : Regular b.side ψ) (hz : Regular b.side z)
    (hv : UniformJet v) :
    Tendsto (fun ε ↦ A.firstChange B (v ε) (tinyPotential b ε * B.val) (tinyPotential b ε * A.val))
      (𝓝[>] 0) (𝓝 0) := by
  unfold firstChange
  refine finite_zero fun a ↦ ?_
  have hh := ((((tiny_left hz B.base (A.first a).lp (hv.val a)).sub
    (tiny_right h A.base (B.first a).lp (hv.val a))).const_mul (2:ℂ)).add
    (tiny_left hz B.base A.base.lp (hv.d a a))).add (tiny_right h A.base B.base.lp (hv.d a a))
  simpa only [firstForm,sub_zero,mul_zero,add_zero] using hh

theorem tiny_second (h : Regular b.side ψ) (hz : Regular b.side z)
    (hv : UniformJet v) :
    Tendsto (fun ε ↦ A.secondChange B (v ε) (tinyPotential b ε * B.val) (tinyPotential b ε * A.val))
      (𝓝[>] 0) (𝓝 0) := by
  have ht (a c i j : Axis b.N) : Tendsto (fun ε ↦ A.secondForm B i j ((v ε).d a c)
      ((v ε).dd a c i) ((v ε).dd a c j) (tinyPotential b ε * B.val) (tinyPotential b ε * A.val))
      (𝓝[>] 0) (𝓝 0) := by
    have hh := (((tiny_left hz B.base (A.second j i).lp (hv.d a c)).add
      (tiny_left hz B.base (A.first j).lp (hv.dd a c i))).sub
      (tiny_right h A.base (B.second i j).lp (hv.d a c))).add
      (tiny_right h A.base (B.first i).lp (hv.dd a c j))
    simpa only [secondForm,add_zero,sub_zero] using hh
  unfold secondChange
  refine finite_zero fun a ↦ finite_zero fun c ↦ ?_
  simpa only [add_zero] using (ht a c c a).add (ht a c a c)

theorem transport_vanish (h : Regular b.side ψ) (hz : Regular b.side z)
    (hv : UniformJet v) (ω : ℝ) :
    Tendsto (fun ε ↦ A.transportError B (v ε)
      (tinyPotential b ε * B.val) (tinyPotential b ε * A.val) ω) (𝓝[>] 0) (𝓝 0) := by
  simpa only [transportError,mul_zero,add_zero] using
    ((A.tiny_second B h hz hv).const_mul (2:ℂ)).add ((A.tiny_first B h hz hv).const_mul (ω:ℂ))

end WaveFrame

end CoulombBEC
