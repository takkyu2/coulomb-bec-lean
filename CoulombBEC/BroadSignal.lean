module

public import CoulombBEC.ContinuousField

/-!
# Fourier envelope away from a translated Coulomb source
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ℓ R : ℝ}

theorem SitePDF.shift_exact {U V W : Site → ℝ} {c : ℝ}
    (hv : SitePDF V) (hu : Integrable U volume) (hw : Integrable W volume) (x : Site)
    (he : ∀ y, V (x-y) ≠ 0 → U y = W y + c) : siteConv U V x = siteConv W V x + c := by
  refine le_antisymm (hv.shift_here hu hw x (fun y hy ↦ (he y hy).le)) ?_
  have hh := hv.shift_here hw hu (c:=-c) x (fun y hy ↦ by rw [he y hy]; linarith)
  linarith only [hh]

def broadSignal (ℓ R : ℝ) :=
  siteConv (siteConv (oneCloud ℓ) (cloudPDF ℓ R)) (cloudPDF ℓ probeRadius)

theorem fineSignal_band (hl : 1 < b.side/2) :
    CloudBand b.side 1 0 1 (fineSignal b.side) :=
  (cloudAt_band hl zero_lt_one hl).conv b.side_pos zero_lt_one
    (smear_pdf b.side_pos probeRadius_pos (probeRadius_small.trans hl))

theorem broadSignal_band (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2) :
    CloudBand b.side R 0 1 (broadSignal b.side R) :=
  (broad_band hl hr hs false).conv b.side_pos hr
    (smear_pdf b.side_pos probeRadius_pos (probeRadius_small.trans hl))

theorem broadSignal_exact (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2)
    (x : Site) (hx : R+3 < siteRadius b.side x) :
    broadSignal b.side R x = fineSignal b.side x + neutralMass R / b.volume := by
  have hv := smear_pdf b.side_pos probeRadius_pos (probeRadius_small.trans hl)
  have hi := cont_int (μ:=volume) (oneCloud_cont hl)
  refine hv.shift_exact (cont_int (siteConv_cont hi (cloudPDF_cont hr _))) hi x ?_
  intro y hy
  have ht := (cloudPDF_ne probeRadius_pos hy).trans probeRadius_small
  have hz := siteRadius_add b.side_pos (x-y) y
  rw [sub_add_cancel] at hz
  exact rowCloud_match hl hr hs false y (by linarith only [hz,hx,ht])

theorem broad_local (hl : 1 < b.side/2) {T : ℝ} (ht : 1 ≤ T) (x : Site) :
    ∃ (R : ℝ) (c : ℝ) (U : Site → ℝ), 0 < R ∧
      1 + siteRadius b.side x ≤ 16*T*R ∧ CloudBand b.side R 0 1 U ∧
      ∀ y, siteRadius b.side (y-x) ≤ T → U y = fineSignal b.side y + c := by
  rcases le_or_gt (1 + siteRadius b.side x) (16*T) with hx|hx
  · exact ⟨1,0,_,zero_lt_one,by simpa using hx,fineSignal_band hl,
      fun y _ ↦ (add_zero _).symm⟩
  let R := (1+siteRadius b.side x)/4
  have hr : 0 < R := by unfold R; linarith only [hx,ht]
  have hs : R < b.side/2 := by unfold R; linarith only [hl,radius_diameter b.side_pos x]
  refine ⟨R,neutralMass R / b.volume,_,hr,?_,broadSignal_band hl hr hs,fun y hy ↦
    broadSignal_exact hl hr hs y ?_⟩
  · have hh : 1+siteRadius b.side x = 4*R := by unfold R; ring
    rw [hh]
    exact mul_le_mul_of_nonneg_right (by linarith only [ht]) hr.le
  have he := siteRadius_add b.side_pos (x-y) y
  rw [sub_add_cancel,radius_flip _ x y] at he
  unfold R
  linarith only [he,hy,hx,ht]

end CoulombBEC
