module

public import CoulombBEC.HaarMesh
public import CoulombBEC.PhysicalTrial

/-!
# Uniform quadrature and compact families of test functions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators
variable {N : ℕ} {ε : ℝ}

theorem partition_fine (he : 0 < ε) :
    ∀ᶠ m : ℕ+ in atTop, 1/(2*((m:ℕ):ℝ)) < ε := by
  obtain ⟨a,ha⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop (⟨a+1,by omega⟩:ℕ+)] with m hm
  have hb : a < (m:ℕ) := hm
  have hc : (a:ℝ) < m.val := by exact_mod_cast hb
  have ht := (div_lt_iff₀ he).mp (ha.trans hc)
  rw [div_lt_iff₀ (by have := m.pos; positivity)]
  nlinarith

theorem configuration_close {H : Torus N × Torus N → ℝ} (h : Continuous H)
    (he : 0 < ε) : ∀ᶠ m : ℕ+ in atTop, ∀ X Y : Torus N,
    |H (meshConfig (meshLabels m.val X),meshConfig (meshLabels m.val Y)) - H (X,Y)| ≤ ε := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous h) ε he
  filter_upwards [partition_fine hd] with m hm X Y
  rw [abs_sub_comm,← Real.dist_eq]
  apply le_of_lt (hδ ?_)
  rw [Prod.dist_eq]
  exact max_lt ((meshLabels_dist m.val X).trans_lt hm) ((meshLabels_dist m.val Y).trans_lt hm)

theorem site_quadrature {Y : Type} [MetricSpace Y] [CompactSpace Y]
    {f : Y × Site → ℝ} (hf : Continuous f) (he : 0 < ε) :
    ∀ᶠ m : ℕ+ in atTop, ∀ y : Y,
      |(𝔼 a : Cell m.val, f (y,meshSite a)) - ∫ z, f (y,z)| ≤ ε := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε he
  filter_upwards [partition_fine hd] with m hm y
  have H := site_mesh m.val
  have hi : Continuous (fun z ↦ f (y,z)) := hf.comp (continuous_const.prodMk continuous_id)
  rw [← H.mean (fun a ↦ f (y,meshSite a)),
    ← integral_sub (H.int (fun a ↦ f (y,meshSite a))) (cont_int hi),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=ε) (ae_of_all _ fun z ↦ ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs,abs_sub_comm,← Real.dist_eq]
  refine (hδ ?_).le
  rw [Prod.dist_eq]
  exact max_lt (by simp [hd]) ((meshIndex_dist m.val z).trans_lt hm)

theorem configuration_quadrature {f : Torus N → ℝ} (hf : Continuous f) (he : 0 < ε) :
    ∀ᶠ m : ℕ+ in atTop,
      |(𝔼 a : Fin N → Cell m.val, f (meshConfig a)) - ∫ X, f X| ≤ ε := by
  filter_upwards [configuration_close
    (show Continuous (fun p : Torus N × Torus N ↦ f p.1) from hf.comp continuous_fst) he]
    with m hm
  have H := configuration_mesh m.val N
  rw [← H.mean (fun a ↦ f (meshConfig a)),
    ← integral_sub (H.int (fun a ↦ f (meshConfig a))) (cont_int hf),← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun X ↦ by
    rw [Real.norm_eq_abs]; exact hm X X)).trans_eq (by simp)

end CoulombBEC
