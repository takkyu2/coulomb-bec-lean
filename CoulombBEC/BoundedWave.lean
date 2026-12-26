module

public import CoulombBEC.AxisDivergence
public import CoulombBEC.PairAlgebra

/-!
# Bounded position multipliers and their physical matrix elements
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {a : Axis N} {U V X Y P Q : FieldFn N}

structure BoundedWave (U : FieldFn N) : Prop where
  meas : AEStronglyMeasurable U volume
  bound : ∃ C : ℝ, ∀ x, ‖U x‖ ≤ C

theorem BoundedWave.lp (h : BoundedWave U) (hx : MemLp X 2 volume) :
    MemLp (U * X) 2 volume := by
  obtain ⟨C,hc⟩ := h.bound
  exact (show Essential U C from ⟨h.meas,ae_of_all _ hc⟩).lp hx

theorem BoundedWave.add (h : BoundedWave U) (k : BoundedWave V) : BoundedWave (U + V) := by
  obtain ⟨C,hc⟩ := h.bound
  obtain ⟨D,hd⟩ := k.bound
  exact ⟨h.meas.add k.meas,C+D,fun x ↦ (norm_add_le _ _).trans (add_le_add (hc x) (hd x))⟩

theorem BoundedWave.mul (h : BoundedWave U) (k : BoundedWave V) : BoundedWave (U * V) := by
  obtain ⟨C,hc⟩ := h.bound
  obtain ⟨D,hd⟩ := k.bound
  exact ⟨h.meas.mul k.meas,C*D,fun x ↦ (norm_mul _ _).trans_le
    (mul_le_mul (hc x) (hd x) (norm_nonneg _) ((norm_nonneg _).trans (hc x)))⟩

theorem BoundedWave.const (c : ℂ) : BoundedWave (fun _ : Torus N ↦ c) :=
  ⟨aestronglyMeasurable_const,‖c‖,fun _ ↦ le_rfl⟩

theorem BoundedWave.smul (h : BoundedWave U) (c : ℂ) : BoundedWave (c • U) :=
  (BoundedWave.const c).mul h

theorem BoundedWave.phase (v : Config N) : BoundedWave (character v) :=
  ⟨(character v).continuous.aestronglyMeasurable,1,fun x ↦ (character_norm v x).le⟩

theorem BoundedWave.sum {ι : Type*} {s : Finset ι} {w : ι → FieldFn N}
    (h : ∀ i ∈ s, BoundedWave (w i)) : BoundedWave (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact const 0
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem AxisJet.val (h : AxisJet ℓ a U V) : BoundedWave U := ⟨h.meas,h.bounded⟩
theorem AxisJet.coeff (h : AxisJet ℓ a U V) : BoundedWave V := ⟨h.slope,h.smooth⟩

def testPair (U X Y : FieldFn N) := wavePair X (U * Y)

theorem testPair_apply (U X Y : FieldFn N) :
    testPair U X Y = ∫ z, conj (X z) * (U z * Y z) := rfl

theorem testPair_smul (U X Y : FieldFn N) (c : ℂ) :
    testPair (c • U) X Y = c * testPair U X Y := by
  rw [testPair,smul_mul_assoc,testPair]
  exact wavePair_smul _ _ _

theorem testPair_add (hu : BoundedWave U) (hv : BoundedWave V)
    (hx : MemLp X 2 volume) (hy : MemLp Y 2 volume) :
    testPair (U + V) X Y = testPair U X Y + testPair V X Y := by
  rw [testPair,add_mul]
  exact wavePair_add hx (hu.lp hy) (hv.lp hy)

theorem AxisJet.by_parts (hu : AxisJet ℓ a U V)
    (hx : Derivative (axisLine ℓ a) X P) (hy : Derivative (axisLine ℓ a) Y Q) :
    testPair U P Y = testPair U X Q + testPair V X Y := by
  exact (hx.ibp (hu.product hy)).trans (wavePair_add hx.1 (hu.val.lp hy.2.lim)
    (hu.coeff.lp hy.1))

end CoulombBEC
