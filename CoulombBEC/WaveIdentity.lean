module

public import CoulombBEC.WaveFrame

/-!
# A first commutator against arbitrary eigenstates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {U : FieldFn N}

theorem testPair_sum_right {ι : Type*} {s : Finset ι} {X : FieldFn N}
    {Y : ι → FieldFn N} (hu : BoundedWave U) (hx : MemLp X 2 volume)
    (hy : ∀ i ∈ s, MemLp (Y i) 2 volume) :
    testPair U X (fun z ↦ ∑ i ∈ s, Y i z) = ∑ i ∈ s, testPair U X (Y i) := by
  simp only [testPair_apply,mul_sum]
  exact integral_finsetSum _ fun i hi ↦ (conjugate_lp hx).integrable_mul (hu.lp (hy i hi))

theorem testPair_sum_left {ι : Type*} {s : Finset ι} {X : ι → FieldFn N}
    {Y : FieldFn N} (hu : BoundedWave U) (hy : MemLp Y 2 volume)
    (hx : ∀ i ∈ s, MemLp (X i) 2 volume) :
    testPair U (fun z ↦ ∑ i ∈ s, X i z) Y = ∑ i ∈ s, testPair U (X i) Y := by
  simp only [testPair_apply,map_sum,sum_mul]
  exact integral_finsetSum _ fun i hi ↦ (conjugate_lp (hx i hi)).integrable_mul (hu.lp hy)

namespace WaveFrame

variable {b : Box} {ψ z : Amp b.N} {E E' : ℝ}
  (A : WaveFrame b.side ψ) (B : WaveFrame b.side z)

theorem trace_pair (ha : Eigen b E ψ) (hb : Eigen b E' z)
    {U : FieldFn b.N} (hu : BoundedWave U) :
    testPair U B.trace A.val - testPair U B.val A.trace =
      ((E'-E:ℝ):ℂ) * testPair U B.val A.val := by
  let R := b.side/4
  have hr : 0 < R := by unfold R; exact div_pos b.side_pos (by norm_num)
  have hs : R < b.side/2 := by unfold R; linarith [b.side_pos]
  rw [testPair_apply,testPair_apply,testPair_apply,← integral_const_mul]
  erw [← integral_sub ((conjugate_lp B.laplace.lp).integrable_mul (hu.lp A.base.lp))
    ((conjugate_lp B.base.lp).integrable_mul (hu.lp A.laplace.lp))]
  apply integral_congr_ae
  filter_upwards [ha.point_equation hr hs A.base A.laplace,
    hb.point_equation hr hs B.base B.laplace] with X hx hy
  simp only [Pi.mul_apply]
  rw [eq_sub_of_add_eq hx,eq_sub_of_add_eq hy]
  simp only [map_sub,map_mul,Complex.conj_ofReal,Complex.ofReal_sub]
  ring

theorem first_commutator (ha : Eigen b E ψ) (hb : Eigen b E' z)
    {U : FieldFn b.N} {dU : Axis b.N → FieldFn b.N}
    (hu : ∀ a, AxisJet b.side a U (dU a)) :
    ((E'-E:ℝ):ℂ) * testPair U B.val A.val = ∑ a, A.flux B a (dU a) := by
  obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp b.particles
  have hm := (hu (i,0)).val
  rw [← A.trace_pair B ha hb hm]
  unfold trace
  rw [testPair_sum_left hm A.base.lp (fun a _ ↦ (B.second a a).lp),
    testPair_sum_right hm B.base.lp (fun a _ ↦ (A.second a a).lp),← sum_sub_distrib]
  exact sum_congr rfl fun a _ ↦ (A.flux_ibp B (hu a)).symm

end WaveFrame

end CoulombBEC
