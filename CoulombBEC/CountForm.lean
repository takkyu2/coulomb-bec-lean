module

public import CoulombBEC.SelectedMass

/-!
# A local square-count bound on polynomial tests, uniform in the particle number
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {b : Box} {ψ : Amp b.N} {F U : FieldFn b.N} {dU : Axis b.N → FieldFn b.N}
    {s : Finset Wave} {c : Wave → ℝ} {D : ℝ}

def crowdTax (D : ℝ) := packetCost + 1/2 + D + (1 + shellConstant)/2

theorem Ground.count_via (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hu : Observable b.side U dU)
    (hp : ∀ {v : Fin b.N → Amp b.N}, (∀ i, Domain b.side (v i)) →
      (∀ i, RealWave (fun X ↦ trigSum s (kick i) c X * (U X * F X)) (v i)) →
      ∑ i, sampledCharge b.side i (v i) ≤ 8*b.N * expect F (jetEnergy dU) +
      (tagCost b.N + 8*b.N*D) * ∑ i, mass (v i)) :
    expect F (fun X ↦ softCount s c X ^ 2 * ‖U X‖^2) ≤
      32 * b.N * sampleCost b.side s c * (expect F (jetEnergy dU) +
      crowdTax D * expect F (fun X ↦ softCount s c X * ‖U X‖^2)) := by
  obtain ⟨w,hw,hw'⟩ := hu.real_wave h.1 hF
  choose v hv hv' using fun i : Fin b.N ↦ (trig_observable b.side s (kick i) c).real_wave hw hw'
  have hs := hp hv hv'
  have ha := mul_le_mul_of_nonneg_right (short_volume b hl hd)
    (sum_nonneg (s := univ) fun i _ ↦ mass_nonneg (v i))
  have he : expect F (fun X ↦ softCount s c X ^ 2 * ‖U X‖^2) =
      mass (∑ p ∈ s, c p • synth v p) := by
    rw [← (count_wave hv').mass_eq]
    simp only [normSq,expect,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_assoc]
  have hj : expect F (fun X ↦ softCount s c X * ‖U X‖^2) = ∑ i, mass (v i) := by
    simp only [softCount,sum_mul]
    rw [expect_sum (f := fun i X ↦ ‖trigSum s (kick i) c X‖^2 * ‖U X‖^2) hF.lp _ (fun i _ ↦
      ((trig_observable b.side s (kick i) c).cont.1.norm.pow _).mul (hu.cont.1.norm.pow _))]
    exact sum_congr rfl fun i _ ↦ (selection_charge b.side_pos hv hv' i).2.symm
  rw [he,hj]
  refine (sample_total hv s c).trans ((mul_le_mul_of_nonneg_left
    ((charge_synthesis b.side_pos hv s).trans
      (mul_le_mul_of_nonneg_left (add_le_add hs ha) (by norm_num : (0:ℝ) ≤ 4)))
    (sampleCost_nn _ _ _)).trans_eq ?_)
  unfold tagCost crowdTax
  ring

theorem Ground.count_form (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hu : Observable b.side U dU)
    (hb : ∀ i : Fin b.N, PacketCentered b.side s (kick i) c)
    (hD : ∀ (i : Fin b.N) X, selectionEnergy b.side s (kick i) c X ≤
      D * ‖trigSum s (kick i) c X‖^2) :
    expect F (fun X ↦ softCount s c X ^ 2 * ‖U X‖^2) ≤
      32 * b.N * sampleCost b.side s c * (expect F (jetEnergy dU) +
      crowdTax D * expect F (fun X ↦ softCount s c X * ‖U X‖^2)) :=
  h.count_via hl hd hF hu (fun hv hw ↦ h.selected_charge hl hF hu hb hD hv hw)

end CoulombBEC
