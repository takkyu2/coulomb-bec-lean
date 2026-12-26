module

public import CoulombBEC.CellPowers
public import CoulombBEC.MomentAbsorption
public import CoulombBEC.PositionLaw

/-!
# Uniform high moments and an exponential estimate for a crowded cell
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N}

theorem Ground.soft_moment (h : Ground b ψ)
    {s : Finset Wave} {c : Wave → ℝ} {d : ℝ}
    (hd : 1 ≤ d) (hF : RealWave F ψ)
    (hv : ∀ (i : Fin b.N) X, ‖trigSum s (kick i) c X‖ ≤ 1)
    (hg : ∀ (i : Fin b.N) X, jetEnergy (packetJet b.side s (kick i) c) X ≤
      cellSlope * ‖trigSum s (kick i) c X‖^2)
    (hc : ∀ {U : FieldFn b.N} {dU}, Observable b.side U dU →
      expect F (fun X ↦ softCount s c X ^ 2 * ‖U X‖^2) ≤
        cellScale * d * (expect F (jetEnergy dU) +
          cellTax * expect F (fun X ↦ softCount s c X * ‖U X‖^2)))
    (n : ℕ) :
    expect F (fun X ↦ softCount (N := b.N) s c X ^ (2*n+4)) ≤ momentLevel d n ^ (2*n+4) := by
  let x := softCount (N := b.N) s c
  let A := ((n:ℝ)+1)^2 * (4*cellSlope)
  let B := cellScale * d
  have hb : 0 ≤ B := mul_nonneg cell_constants.1 (zero_le_one.trans hd)
  have hx : Continuous x := count_cont s c
  have h1 : Continuous (fun X ↦ A * x X ^ (2*n+1)) := continuous_const.mul (hx.pow _)
  have h2 : Continuous (fun X ↦ cellTax * x X ^ (2*n+3)) := continuous_const.mul (hx.pow _)
  have h3 : Continuous (fun X ↦ x X ^ (2*n+4)) := hx.pow _
  let C := momentLevel d n ^ (2*n+4)
  have h4 : Continuous (fun _ : Torus b.N ↦ C) := continuous_const
  have htest := hc (power_test s c b.side (n+1))
  have he : ∀ X, ‖(softCount (N := b.N) s c X:ℂ)^(n+1)‖^2 = x X ^ (2*n+2) := by
    intro X
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (count_nn s c _)]
    unfold x
    ring
  have hy : expect F (fun X ↦ x X ^ (2*n+4)) ≤ B *
      expect F (fun X ↦ A*x X^(2*n+1)+cellTax*x X^(2*n+3)) := by
    rw [expect_add hF.lp h1 h2,expect_scale _ cellTax]
    simp only [he] at htest
    have hg' : expect F (fun X ↦ x X ^ (2*n+4)) ≤ B * (expect F (jetEnergy
        (powerJet s c b.side (n+1))) + cellTax * expect F (fun X ↦ x X^(2*n+3))) := by
      have hu (X) : softCount (N := b.N) s c X ^ 2 * x X ^ (2*n+2) = x X ^ (2*n+4) := by
        unfold x
        ring
      have hv (X) : softCount (N := b.N) s c X * x X ^ (2*n+2) = x X ^ (2*n+3) := by
        unfold x
        ring
      simpa only [hu,hv] using htest
    exact hg'.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (expect_mono hF.lp (power_test s c b.side (n+1)).energy_cont
        h1 (fun X ↦ count_power_cost s c hv hg X n)) _) hb)
  have hd' : Continuous (fun X ↦ 2 * B * (A*x X^(2*n+1)+cellTax*x X^(2*n+3))) :=
    continuous_const.mul (h1.add h2)
  have hh : Continuous (fun X ↦ x X ^ (2*n+4) + C) := h3.add h4
  have hu := expect_mono hF.lp hd' hh fun X ↦ cell_mono_all hd (count_nn s c X) n
  rw [expect_scale,expect_add hF.lp h3 h4,expect_const,hF.mass_eq,h.2.2.1,mul_one] at hu
  change expect F (fun X ↦ x X ^ (2*n+4)) ≤ C
  linear_combination 2*hy + hu

theorem Ground.soft_tail (h : Ground b ψ)
    {s : Finset Wave} {c : Wave → ℝ} {d : ℝ}
    (hd : 1 ≤ d) (hF : RealWave F ψ)
    (hv : ∀ (i : Fin b.N) X, ‖trigSum s (kick i) c X‖ ≤ 1)
    (hg : ∀ (i : Fin b.N) X, jetEnergy (packetJet b.side s (kick i) c) X ≤
      cellSlope * ‖trigSum s (kick i) c X‖^2)
    (hc : ∀ {U : FieldFn b.N} {dU}, Observable b.side U dU →
      expect F (fun X ↦ softCount s c X ^ 2 * ‖U X‖^2) ≤
        cellScale * d * (expect F (jetEnergy dU) +
          cellTax * expect F (fun X ↦ softCount s c X * ‖U X‖^2)))
    (n : ℕ) {A : Set (Torus b.N)}
    (hA : MeasurableSet A) (ha : ∀ X ∈ A, 2 * momentLevel d n ≤ softCount (N := b.N) s c X) :
    (∫ X in A, ‖F X‖^2) ≤ (1/2:ℝ) ^ (2*n+4) := by
  let C := momentLevel d n
  let k := 2*n+4
  have hp := momentLevel_pos hd n
  have hck : 0 < (2*C)^k := pow_pos (mul_pos (by norm_num) hp) _
  apply (mul_le_mul_iff_right₀ hck).mp
  rw [← mul_pow,show 2*C*(1/2)=C by ring]
  refine le_trans ?_ (h.soft_moment hd hF hv hg hc n)
  rw [← integral_const_mul,← integral_indicator hA]
  refine integral_mono (((normSq_int hF.lp).const_mul _).indicator hA)
    (expect_int hF.lp (show Continuous (fun X ↦ softCount (N := b.N) s c X^k) from
      (count_cont s c).pow _)) fun X ↦ ?_
  by_cases hx : X ∈ A
  · rw [Set.indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos (by norm_num) hp).le
      (ha X hx) _) (sq_nonneg _)
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (pow_nonneg (count_nn s c _) _) (sq_nonneg _)

theorem Ground.count_moment (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hF : RealWave F ψ) (n : ℕ) :
    expect F (fun X ↦ cellCount b.side X ^ (2*n+4)) ≤ momentLevel b.density n ^ (2*n+4) :=
  h.soft_moment hd hF (cell_amp_le hl) (cell_grad hl) (fun hu ↦ h.cell_form hl hd hF hu)
    n

theorem Ground.count_tail (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hF : RealWave F ψ) (n : ℕ) {A : Set (Torus b.N)}
    (hA : MeasurableSet A) (ha : ∀ X ∈ A, 2 * momentLevel b.density n ≤ cellCount b.side X) :
    (∫ X in A, ‖F X‖^2) ≤ (1/2:ℝ) ^ (2*n+4) :=
  h.soft_tail hd hF (cell_amp_le hl) (cell_grad hl) (fun hu ↦ h.cell_form hl hd hF hu)
    n hA ha

end CoulombBEC
