module

public import CoulombBEC.InstalledLabel
public import CoulombBEC.TrialLower

/-!
# Averaging a prescribed one-label replacement in the variational inequality
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {i j : Fin N} {W : Torus N → ℝ} {F : FieldFn N}
variable {c : ℝ} {u : Site → ℂ}

def orbitalWeight (i : Fin N) (u : Site → ℂ) (X : Torus N) := ‖atLabel i u X‖^2

def placeCost (i : Fin N) (u : Site → ℂ) (W : Torus N → ℝ) :=
  replaceAvg i (fun X ↦ W X * orbitalWeight i u X)

theorem SiteTrial.weight_cont (h : SiteTrial ℓ c u) (i : Fin N) :
    Continuous (orbitalWeight i u) := (h.cont.comp (continuous_site i)).norm.pow 2

theorem placeCost_eq (i : Fin N) (u : Site → ℂ) (W : Torus N → ℝ) (X : Torus N) :
    placeCost i u W X = ∫ z, W (replace X i z) * ‖u z‖^2 := by
  simp only [placeCost,replaceAvg,orbitalWeight,atLabel,site_replace]

theorem TestFloor.install (h : TestFloor ℓ E W) (hl : 0 < ℓ) (hu : SiteTrial ℓ c u)
    (hf : BoxSmooth ℓ F) (i : Fin N) (z : Site) :
    E * (∫ X, orbitalWeight i u X * ‖F (replace X i z)‖^2) ≤
    ((∫ X, dirDensity ℓ (atLabel i u) X * ‖F (replace X i z)‖^2) +
     (∫ X, orbitalWeight i u X * dirDensity ℓ F (replace X i z))) +
     ∫ X, W X * orbitalWeight i u X * ‖F (replace X i z)‖^2 := by
  have ht := h.2 _ (hu.install_smooth hl hf i z)
  simp only [normSq,norm_install,expect,← mul_assoc] at ht
  refine ht.trans (add_le_add ?_ le_rfl)
  have hs : Continuous (fun X : Torus N ↦ replace X i z) :=
    (continuous_replace i).comp (continuous_id.prodMk continuous_const)
  have he := cont_int (μ:=volume) (show Continuous (fun X ↦ dirDensity ℓ (atLabel i u) X *
      ‖F (replace X i z)‖^2) from
    ((hu.smooth i).dir_cont hl).mul (((hf.cont hl).comp hs).norm.pow 2))
  have hh := cont_int (μ:=volume) (show Continuous (fun X ↦ orbitalWeight i u X *
      dirDensity ℓ F (replace X i z)) from
    (hu.weight_cont i).mul ((hf.dir_cont hl).comp hs))
  rw [← integral_add he hh]
  exact integral_mono (cont_int ((hu.install_smooth hl hf i z).dir_cont hl)) (he.add hh)
    (hu.dir_install hl hf i z)

theorem int_fun_add {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun y ↦ f y + g y) μ := hf.add hg

theorem TestFloor.replace (h : TestFloor ℓ E W) (hl : 0 < ℓ) (hu : SiteTrial ℓ c u) (i : Fin N) :
    TestFloor ℓ (E-c) (placeCost i u W) := by
  have hw := int_times_cont h.1 (hu.weight_cont i)
  refine ⟨replace_avg_int i hw,fun F hf ↦ ?_⟩
  have hn : Continuous (fun X ↦ ‖F X‖^2) := (hf.cont hl).norm.pow 2
  have hm : Integrable (orbitalWeight i u) volume := cont_int (hu.weight_cont i)
  have hd : Integrable (dirDensity ℓ (atLabel i u)) volume := cont_int ((hu.smooth i).dir_cont hl)
  have ha := replace_mixed_int i hm hn
  have hb := replace_mixed_int i hd hn
  have hc := replace_mixed_int i hm (hf.dir_cont hl)
  have he := replace_mixed_int i hw hn
  have hh := integral_mono (ha.const_mul E) (int_fun_add (int_fun_add hb hc) he) (h.install hl hu hf i)
  rw [integral_const_mul,integral_add (int_fun_add hb hc) he,integral_add hb hc,
    replace_avg_swap i hm hn,replace_avg_swap i hd hn,replace_avg_swap i hm (hf.dir_cont hl),
    replace_avg_swap i hw hn] at hh
  have ht : (∫ X, replaceAvg i (dirDensity ℓ (atLabel i u)) X * ‖F X‖^2) ≤ c * normSq F := by
    rw [normSq,← integral_const_mul]
    exact integral_mono (int_times_cont (replace_avg_int i hd) hn) ((cont_int hn).const_mul c)
      fun X ↦ mul_le_mul_of_nonneg_right (hu.cost i X) (sq_nonneg _)
  have hx (X : Torus N) : replaceAvg i (orbitalWeight i u) X = 1 := hu.mass_avg i X
  simp only [hx,one_mul] at hh
  rw [sub_mul]
  unfold expect placeCost normSq at *
  linarith only [ht,hh]

end CoulombBEC
