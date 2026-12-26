module

public import CoulombBEC.SoftExpectation
public import CoulombBEC.SoftOrder
public import CoulombBEC.FormPerturbation

/-!
# Approximating the physical Hamiltonian from below with its form bound intact
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {E ε R C a K : ℝ} {H : Torus b.N → ℝ}

def pointEnergy (b : Box) := pairPotential b (greenKernel b.side 1)

theorem point_int (hl : 1 < b.side/2) : Integrable (pointEnergy b) volume :=
  (green_kernel (b:=b) zero_lt_one hl).integrable

theorem point_below (hh : Continuous H) : ∃ C : ℝ, ∀ X, -C ≤ (pointEnergy b - H) X := by
  obtain ⟨A,hA⟩ := green_floor b
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image hh.continuousOn
  refine ⟨B-A,fun X ↦ ?_⟩
  rw [Pi.sub_apply,pointEnergy]
  have hx : H X ≤ B := hB (Set.mem_image_of_mem _ (Set.mem_univ X))
  linarith only [hA X,hx]

theorem TestFloor.soft (h : TestFloor b.side E (pointEnergy b - H))
    (hh : Continuous H) (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2) (hk : 0 < K)
    (hc : ∀ X, -C ≤ (pointEnergy b-H) X) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : smearError b.side_pos K R ≤ a) :
    TestFloor b.side (E - a*(E + C + b.N)) (pairPotential b (cloudAt b.side R) - H) := by
  have hp := b.side_pos
  have hi := cont_int (μ:=volume) ((soft_smooth hl hr hs).cont hp)
  refine h.perturb hp (hi.sub (cont_int hh)) ha ha' hc (fun F hf ↦ ?_)
  rw [expect_penalty hf hp (point_int hl) hh,expect_penalty hf hp hi hh,sub_sub_sub_cancel_right]
  have hn : 0 ≤ normSq F := integral_nonneg fun _ ↦ sq_nonneg _
  have hm : 0 ≤ ∫ X, dirDensity b.side F X :=
    integral_nonneg fun X ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ((le_abs_self _).trans (soft_expectation hl hr hs hk hf)).trans
    (mul_le_mul_of_nonneg_right hd (by positivity))

theorem TestFloor.smooth_below (h : TestFloor b.side E (pointEnergy b - H))
    (hh : Continuous H) (hl : 1 < b.side/2) (he : 0 < ε) :
    ∃ W, BoxSmooth b.side W ∧ W ≤ᵐ[volume] pointEnergy b ∧
      TestFloor b.side (E-ε) (W-H) := by
  obtain ⟨C,hC⟩ := point_below hh
  have hx : ∀ᶠ a in 𝓝[>] (0:ℝ), a*(E+C+b.N) + neutralFactor b * (a/b.volume) < ε := by
    have hc : Continuous (fun a : ℝ ↦ a*(E+C+b.N) + neutralFactor b * (a/b.volume)) :=
      by fun_prop
    exact (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa using he))
  obtain ⟨a,ha,ha',ha''⟩ := (hx.and ((eventually_lt_nhds zero_lt_one).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0)) |>.and self_mem_nhdsWithin)).exists
  obtain ⟨K,hk,hK⟩ := small_smearing b.side_pos (show 0 < a from ha'')
  have hb := half_pos b.side_pos
  obtain ⟨R,⟨hd,hm⟩,hs,hr⟩ := (hK.and ((eventually_lt_nhds hb).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0)) |>.and self_mem_nhdsWithin)).exists
  let z := neutralFactor b * (a/b.volume)
  let G := pairPotential b (cloudAt b.side R)
  have hg : BoxSmooth b.side G := soft_smooth hl hr hs
  refine ⟨(fun _ ↦ -z) + G,(BoxSmooth.const _ _).add hg,?_,?_⟩
  · filter_upwards [soft_le hl hr hs] with X hX
    have hz : neutralFactor b * (neutralMass R / b.volume) ≤ z :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm b.vol_pos.le) (neutralFactor_nn b)
    rw [Pi.add_apply]
    change -z + G X ≤ pointEnergy b X
    change G X ≤ pointEnergy b X + _ at hX
    linarith only [hz,hX]
  have hw := (h.soft hh hl hr hs hk hC (le_of_lt ha'') ha'.le hd).shift b.side_pos (-z)
  rw [show ((fun _ ↦ -z) + G - H) = (fun X ↦ -z + (G-H) X) by
    funext X; exact add_sub_assoc ..]
  exact hw.reduce (by unfold z; linarith only [ha])

end CoulombBEC
