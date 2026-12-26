module

public import CoulombBEC.FineDipoles

/-!
# No volume loss on passing from the sampling rule to a continuous reading
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}
    {x₀ x₁ : Q → Site}

def smoothPotential (b : Box) (X : Torus b.N) (x : Site) :=
  (∑ i, fineSignal b.side (site X i-x)) / b.density

def fineAverage (b : Box) (a : J → Site) (μ : J → ℝ) (X : Torus b.N) (x : Site) :=
  (∑ i, ∑ y, oneCloud b.side (site X i-a y) * fineMass b a μ x y) / b.density

theorem FineRule.sum_error (m : FineRule b s a μ) (X : Torus b.N) (x : Site) :
    |fineAverage b a μ X x - smoothPotential b X x| ≤ 1 := by
  rw [fineAverage,smoothPotential,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos b.density_pos,
    div_le_iff₀ b.density_pos,one_mul]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ ↦ m.approximate x (site X i)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Box.density]
  ring

omit [Fintype Q] in
theorem fine_read (a : J → Site) (μ : J → ℝ) (x₀ x₁ : Q → Site)
    (q : Q) (X : Torus b.N) :
    cloudMeter b a (fineDiff b a μ x₀ x₁) q X =
      dipoleUnit * (fineAverage b a μ X (x₁ q) - fineAverage b a μ X (x₀ q)) := by
  rw [cloudMeter,fineAverage,fineAverage,← sub_div,← mul_div_assoc,
    ← sum_sub_distrib,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  change oneCloud b.side _ * fineDiff _ _ _ _ _ _ _ = _
  rw [fineDiff]; ring

omit [Fintype Q] in
theorem FineRule.read_large (m : FineRule b s a μ) {B : ℝ} {q : Q} {X : Torus b.N}
    (ht : 2 + B/dipoleUnit ≤ |smoothPotential b X (x₁ q) - smoothPotential b X (x₀ q)|) :
    B ≤ |cloudMeter b a (fineDiff b a μ x₀ x₁) q X| := by
  rw [fine_read,abs_mul,abs_of_pos dipoleUnit_pos,mul_comm,← div_le_iff₀ dipoleUnit_pos]
  have h₀ := abs_le.mp (m.sum_error X (x₀ q))
  have h₁ := abs_le.mp (m.sum_error X (x₁ q))
  rcases le_abs.mp ht with h|h
  · exact le_trans (by linarith only [h,h₀.2,h₁.1]) (le_abs_self _)
  exact le_trans (by linarith only [h,h₀.1,h₁.2]) (neg_le_abs _)

end CoulombBEC
