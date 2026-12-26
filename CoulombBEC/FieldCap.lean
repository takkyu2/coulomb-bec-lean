module

public import CoulombBEC.Clearance
public import CoulombBEC.PositionWidth
public import CoulombBEC.GradientBudget

/-!
# Separate domination before taking a limit and the finite cost after it
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {R C D : ℝ} {p : Wave} {F : FieldFn b.N}
    {U V W : ℝ → VectorWave b.N}

def vectorPower {N : ℕ} (U : VectorWave N) (X : Torus N) := ∑ a, ‖U a X‖^2

theorem vectorPower_nn {N : ℕ} (U : VectorWave N) (X : Torus N) : 0 ≤ vectorPower U X :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem component_power {N : ℕ} (U : VectorWave N) (X : Torus N) (a : Axis N) :
    ‖U a X‖^2 ≤ vectorPower U X :=
  single_le_sum (f := fun c ↦ ‖U c X‖^2) (fun _ _ ↦ sq_nonneg _) (mem_univ a)

theorem vectorPower_mul {N : ℕ} (U : VectorWave N) (F : FieldFn N) (X : Torus N) :
    vectorPower (fun a ↦ U a * F) X = vectorPower U X * ‖F X‖^2 := by
  simp only [vectorPower,Pi.mul_apply,norm_mul,mul_pow,sum_mul]

def FieldCap (b : Box) (R : ℝ) (p : Wave) (F : FieldFn b.N)
    (U : ℝ → VectorWave b.N) (C : ℝ) :=
  ∃ (G : Torus b.N → ℝ) (T : ℝ), IntBudget volume G C ∧ 0 ≤ T ∧
    ∀ᵐ X, ∀ ε, SmallBand b.side R ε p →
      (Clearance b.side ε X → vectorPower (U ε) X ≤ G X) ∧
      vectorPower (U ε) X ≤ T * (collisionWeight b.side X * ‖F X‖)^2 + G X

namespace FieldCap

theorem uniform {G : Torus b.N → ℝ} (hg : IntBudget volume G C)
    (he : ∀ᵐ X, ∀ ε, SmallBand b.side R ε p → vectorPower (U ε) X ≤ G X) :
    FieldCap b R p F U C :=
  ⟨G,0,hg,le_rfl,he.mono fun X hx ε h ↦ ⟨fun _ ↦ hx ε h, by simpa using hx ε h⟩⟩

theorem weaken (hu : FieldCap b R p F U C) (hd : C ≤ D) : FieldCap b R p F U D := by
  obtain ⟨G,T,hg,ht,he⟩ := hu
  exact ⟨G,T,hg.weaken hd,ht,he⟩

theorem congr (hu : FieldCap b R p F U C)
    (he : ∀ ε, SmallBand b.side R ε p → U ε = V ε) : FieldCap b R p F V C := by
  obtain ⟨G,T,hg,ht,hv⟩ := hu
  exact ⟨G,T,hg,ht,hv.mono fun X hx ε h ↦ by rw [← he ε h]; exact hx ε h⟩

theorem combine (hu : FieldCap b R p F U C) (hv : FieldCap b R p F V D)
    (he : ∀ ε, SmallBand b.side R ε p → ∀ X a,
      ‖W ε a X‖ ≤ ‖U ε a X‖ + ‖V ε a X‖) :
    FieldCap b R p F W (2*(C+D)) := by
  obtain ⟨G,T,hg,ht,hh⟩ := hu
  obtain ⟨J,S,hj,hs,hm⟩ := hv
  refine ⟨_,2*(T+S),(hg.add hj).scale zero_le_two,by positivity,?_⟩
  filter_upwards [hh,hm] with X hx hy
  intro ε h
  have hk : vectorPower (W ε) X ≤ 2*(vectorPower (U ε) X + vectorPower (V ε) X) := by
    rw [vectorPower,vectorPower,vectorPower,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun a _ ↦ (pow_le_pow_left₀ (norm_nonneg _) (he ε h X a) 2).trans ?_
    nlinarith only [sq_nonneg (‖U ε a X‖ - ‖V ε a X‖)]
  refine ⟨fun hz ↦ hk.trans (mul_le_mul_of_nonneg_left
    (add_le_add ((hx ε h).1 hz) ((hy ε h).1 hz)) zero_le_two),?_⟩
  exact hk.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (hx ε h).2 (hy ε h).2) zero_le_two).trans_eq (by ring))

theorem add (hu : FieldCap b R p F U C) (hv : FieldCap b R p F V D) :
    FieldCap b R p F (fun ε ↦ U ε + V ε) (2*(C+D)) :=
  hu.combine hv (fun _ _ _ _ ↦ norm_add_le _ _)

theorem sub (hu : FieldCap b R p F U C) (hv : FieldCap b R p F V D) :
    FieldCap b R p F (fun ε ↦ U ε - V ε) (2*(C+D)) :=
  hu.combine hv (fun _ _ _ _ ↦ norm_sub_le _ _)

theorem twice (hu : FieldCap b R p F U C) :
    FieldCap b R p F (fun ε ↦ (2:ℂ) • U ε) (4*C) := by
  refine ((hu.add hu).weaken (le_of_eq (by ring : 2*(C+C) = 4*C))).congr fun ε _ ↦ ?_
  funext a X
  exact (two_mul _).symm

end FieldCap

end CoulombBEC
