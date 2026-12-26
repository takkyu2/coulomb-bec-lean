module

public import CoulombBEC.SmoothCore
public import CoulombBEC.RandomPlacement

/-!
# Comparing the potential gains against the true ground-state law
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {W Y : Torus N → ℝ} {b : Box} {U : Site → ℝ}
    {ψ : Amp b.N} {F : FieldFn b.N} {H : Torus b.N → ℝ}

theorem TestFloor.mono_ae (h : TestFloor ℓ E W) (hl : 0 < ℓ)
    (hy : Integrable Y volume) (hle : W ≤ᵐ[volume] Y) : TestFloor ℓ E Y := by
  refine ⟨hy,fun G hg ↦ (h.2 G hg).trans (add_le_add le_rfl ?_)⟩
  have hc : Continuous (fun X ↦ ‖G X‖^2) := (hg.cont hl).norm.pow 2
  exact integral_mono_ae (int_times_cont h.1 hc) (int_times_cont hy hc)
    (hle.mono fun X hx ↦ mul_le_mul_of_nonneg_right hx (sq_nonneg _))

theorem Ground.test_gap (h : Ground b ψ) (hF : RealWave F ψ)
    (hu : SiteKernel b U (green b.side)) (hc : Continuous H)
    (hw : TestFloor b.side (form b.side ψ) (pairPotential b U - H)) :
    expect F H ≤ 0 := by
  choose B hs hb using fun n ↦ (testCut_core b.side_pos ψ n).smooth_rep b.side
  have he (n) : expect (B n) H ≤
      form b.side (testCut b.side n ψ) - form b.side ψ * mass (testCut b.side n ψ) := by
    have hk : expect (B n) (pairPotential b U - H) =
        positionPotential b.side (B n) - expect (B n) H := by
      rw [← hu.expect (hs n)]
      have hm : Continuous (fun X ↦ ‖B n X‖^2) := ((hs n).cont b.side_pos).norm.pow 2
      simp only [expect,Pi.sub_apply,sub_mul,integral_sub (int_times_cont hu.integrable hm)
        (int_times_cont (cont_int hc) hm)]
    have hp : positionForm b.side (B n) = form b.side (testCut b.side n ψ) := by
      have hg : fc (B n) = CoulombBEC.embed (testCut b.side n ψ) := funext (hb n).formula
      simp [((hs n).form_domain b.side_pos).form_eq,hg,complexForm]
    have hh := hw.2 (B n) (hs n)
    rw [hk,(hb n).mass_eq,← (hs n).kin_eq b.side_pos,← add_sub_assoc,
      ← positionForm,hp] at hh
    linarith only [hh]
  have ht := core_form_limit b.side_pos h.1
  have hd := (ht.sub ((core_mass h.1).const_mul (form b.side ψ))).comp coreIndex_top
  rw [h.2.2.1,mul_one,sub_self] at hd
  exact le_of_tendsto_of_tendsto' ((cut_strong h.1 hF hb).expect_limit hc) hd
    (fun _ ↦ he _)

end CoulombBEC
