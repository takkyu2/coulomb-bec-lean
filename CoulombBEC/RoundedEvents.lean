module

public import CoulombBEC.PathEvents
public import CoulombBEC.RareAlternatives

/-!
# Endpoint probability of any lattice predicate after rounding
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

variable {b : Box} {F : FieldFn b.N} {f : Amp b.N} {τ E : ℝ}

theorem RealWave.rounded (hf : RealWave F f) {m : ℕ+} (P : Sites b.N m → Prop) :
    expect F (fun X ↦ flag (P (meshLabels m.val X))) =
      (positionLaw F).real {X | P (meshLabels m.val X)} := by
  classical
  let S := {X : Torus b.N | P (meshLabels m.val X)}
  have he : S = ⋃ x : {w // P w}, {X | meshLabels m.val X = x.val} := by
    ext X
    exact ⟨fun hp ↦ Set.mem_iUnion.mpr ⟨⟨_,hp⟩,rfl⟩,fun hx ↦ by
      obtain ⟨x,h⟩ := Set.mem_iUnion.mp hx
      change meshLabels m.val X = x.val at h
      exact show P (meshLabels m.val X) from h.symm ▸ x.property⟩
  have hs : MeasurableSet S := by
    rw [he]
    exact MeasurableSet.iUnion (fun x ↦ meshLabels_meas x.val)
  rw [hf.prob_event hs,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with X
  by_cases hp : P (meshLabels m.val X)
  · rw [flag_yes hp,one_mul,Set.indicator_of_mem (show X ∈ S from hp)]
  · rw [flag_no hp,zero_mul,Set.indicator_of_notMem (show X ∉ S from hp)]

theorem PathGrid.Ready.end_event {j : PathGrid b τ} (h : j.Ready E)
    (hf : RealWave F f) (hn : j.Near F) (hτ : 0 < τ) (ht : τ ≤ 1)
    (P : j.Point → Prop) :
    j.chance E (fun y ↦ P (j.finish y)) ≤
      (positionLaw F).real {X | P (meshLabels j.m.val X)} + 123*j.err := by
  let H := fun x ↦ flag (P x)
  have ha := GroundMesh.marginal h.1 (j.step_pos hτ) h.2.1.le h.2.2.1
    ((j.inner_duration hτ).trans ht) (Fin.last (j.n+1)) (H:=H) zero_le_one (fun _ ↦ flag_abs _)
  have hb := hn H 1 zero_le_one (fun _ ↦ flag_abs _)
  rw [← hf.rounded (m:=j.m) P]
  change (𝔼 y : j.Path, ensemble b E j.s j.cap j.u y * H (y (Fin.last (j.n+1)))) ≤
    expect F (fun X ↦ H (meshLabels j.m.val X)) + 123*j.err
  linarith only [(le_abs_self _).trans ha,(le_abs_self _).trans hb]

end CoulombBEC
