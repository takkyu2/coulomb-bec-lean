module

public import CoulombBEC.WeightedTime
public import CoulombBEC.TestGap
public import CoulombBEC.Mixture

/-!
# A strictly positive form bound persists during one short heat step
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ ε : ℝ} {U W : Torus N → ℝ}

theorem moving_smooth (hu : BoxSmooth ℓ U) (hw : BoxSmooth ℓ W) (s : ℝ) :
    BoxSmooth ℓ (movingTest U W s) := hu.sub (hw.scale _)

theorem moving_cost (hu : BoxSmooth ℓ U) (hw : BoxSmooth ℓ W) (hl : 0 < ℓ) :
    Continuous (fun p : ℝ × Torus N ↦ realDir ℓ (movingTest U W p.1) p.2) := by
  unfold realDir
  refine continuous_finsetSum _ fun a _ ↦ ?_
  simp only [movingTest,hu.d_sub (hw.scale _) hl,hw.d_scale hl,
    Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  exact (((hu.d a).cont hl).comp continuous_snd |>.sub
    (continuous_fst.mul (((hw.d a).cont hl).comp continuous_snd))).pow 2

theorem uniform_short {G : ℝ × Torus N → ℝ} {g : Torus N → ℝ}
    (hc : Continuous G) (hg : Continuous g) (he : ∀ X, G (0,X) < g X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc 0 δ, ∀ X, G (s,X) < g X := by
  let A := {p : ℝ × Torus N | G p < g p.2}
  have ho : IsOpen A := isOpen_lt hc (hg.comp continuous_snd)
  have hx : ({0} : Set ℝ) ×ˢ (Set.univ : Set (Torus N)) ⊆ A := by
    rintro ⟨s,X⟩ hX
    have hh : s = 0 := hX.1
    subst s
    exact he X
  obtain ⟨S,T,hS,_,h₀,hT,ha⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ ho hx
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds (h₀ (Set.mem_singleton 0)))
  refine ⟨δ/2,half_pos hδ,fun s hs X ↦ ?_⟩
  have hm : s ∈ S := hh (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact hs.2.trans_lt (half_lt_self hδ))
  exact ha (show (s,X) ∈ S ×ˢ T from ⟨hm,hT (Set.mem_univ _)⟩)

theorem TestFloor.start_move (h : TestFloor ℓ ε (W - realDir ℓ U)) (he : 0 < ε)
    (hu : BoxSmooth ℓ U) (hw : BoxSmooth ℓ W) (hl : 0 < ℓ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc 0 δ, TestFloor ℓ 0 (W - realDir ℓ (movingTest U W s)) := by
  have ha (X : Torus N) : realDir ℓ (movingTest U W 0) X < realDir ℓ U X + ε := by
    rw [movingTest,zero_smul,sub_zero]; exact lt_add_of_pos_right _ he
  obtain ⟨δ,hδ,hh⟩ := uniform_short (g:=fun X ↦ realDir ℓ U X + ε) (moving_cost hu hw hl)
    ((hu.real_cont hl).add continuous_const) ha
  refine ⟨δ,hδ,fun s hs ↦ ?_⟩
  have hz : 0 - -ε = ε := by ring
  rw [← hz] at h
  refine (h.offset hl).mono_ae hl
    (cont_int ((hw.cont hl).sub ((moving_smooth hu hw s).real_cont hl))) (ae_of_all _ fun X ↦ ?_)
  have ht : realDir ℓ (movingTest U W s) X < realDir ℓ U X + ε :=
    hh s hs X
  simp only [Pi.sub_apply]
  linarith only [ht]

end CoulombBEC
