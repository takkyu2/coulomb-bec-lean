module

public import CoulombBEC.CloudMoments
public import CoulombBEC.PhaseBounds
public import CoulombBEC.CloudProbe
public import CoulombBEC.TallySlope

/-!
# Smooth cloud meters in the physical chart
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {ℓ R : ℝ} {N : ℕ} {b : Box} {H : Site → ℝ} {v : Wave → ℝ}

def cloudAt (ℓ R : ℝ) := siteConv (greenKernel ℓ 1) (cloudPDF ℓ R)

theorem kernel_fourier (hc : Continuous H) (hs : Summable v)
    (he : ∀ p, siteCoeff (fun x ↦ (H x:ℂ)) p = (v p:ℂ)) :
    (fun x ↦ (H x:ℂ)) = siteSeries v := by
  have ht := Complex.continuous_ofReal.comp hc
  have hu := siteSeries_cont hs
  refine (Continuous.ae_eq_iff_eq volume ht hu).mp (site_unique
    (ht.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_)
  intro p
  rw [siteSeries_coeff hs]
  exact he p

theorem cloudAt_fourier (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2) :
    (fun x ↦ (cloudAt b.side R x:ℂ)) = siteSeries (cloudSymbol b.side R) := by
  have hi := greenKernel_int b.side_pos hl
  have hv := cloudPDF_cont hr b.side
  refine kernel_fourier (siteConv_cont hi hv) (cloud_rapid b.side_pos hr).sum ?_
  intro p
  rw [cloudAt,siteConv_coeff hi (cont_int hv),cloudPDF_coeff b.side_pos hr hs,
    (green_kernel zero_lt_one hl).symbol,← Complex.ofReal_mul,cloudSymbol,Box.volume]
  congr 1
  ring

theorem cloudAt_smooth (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2)
    (i : Fin N) (y : Site) : BoxSmooth b.side (fun X ↦ cloudAt b.side R (site X i-y)) := by
  let c := fun p ↦ (cloudSymbol b.side R p:ℂ) * conj (waveFn p y)
  let F := fun p ↦ ((c p • (character (kick i p) : FieldFn N)) ∘ wrap b.side)
  have he : ContDiff ℝ ∞ (fun x ↦ ∑' p, F p x) := by
    refine contDiff_tsum (v:=fun n p ↦ (3*radius b.side p)^n * ‖c p‖)
      (fun p ↦ (BoxSmooth.phase b.side _).scale (c p)) ?_
      (fun n p x _ ↦ phase_bound b.side_pos i p (c p) n x)
    intro n _
    simpa only [c,norm_mul,RCLike.norm_conj,wave_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,mul_assoc] using
      (cloud_moment_sum b.side_pos hr n).mul_left (3^n)
  have hx : (fun X ↦ cloudAt b.side R (site X i-y)) ∘ wrap b.side =
      Complex.reCLM ∘ (fun x ↦ ∑' p, F p x) := by
    funext x
    have ha := congrFun (cloudAt_fourier hl hr hs) (site (wrap b.side x) i-y)
    apply_fun Complex.re at ha
    refine ha.trans (congrArg Complex.re (tsum_congr fun p ↦ ?_))
    simp only [F,c,Function.comp_apply,Pi.smul_apply,smul_eq_mul,character_kick,wave_difference]
    ring
  unfold BoxSmooth
  rw [hx]
  exact Complex.reCLM.contDiff.comp he

variable {J Q : Type} [Fintype J]

theorem cloudMeter_smooth (hl : 1 < b.side/2) (a : J → Site) (e : Q → J → ℝ) (q : Q) :
    BoxSmooth b.side (cloudMeter b a e q) := by
  have hi (i : Fin b.N) : BoxSmooth b.side (fun X ↦ cloudSignal b.side a e false q (site X i)) :=
    BoxSmooth.finSum (s:=univ) fun y _ ↦
      (cloudAt_smooth hl zero_lt_one hl i (a y)).mul (BoxSmooth.const _ (e q y))
  have he : cloudMeter b a e q = fun X ↦ (∑ i, cloudSignal b.side a e false q (site X i)) *
      b.density⁻¹ := by funext X; rw [cloudMeter,div_eq_mul_inv]
  rw [he]
  exact (BoxSmooth.finSum (s:=univ) fun i _ ↦ hi i).mul (BoxSmooth.const _ _)

end CoulombBEC
