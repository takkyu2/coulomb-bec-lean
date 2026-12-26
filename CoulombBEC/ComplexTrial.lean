module

public import CoulombBEC.NetworkFloor
public import CoulombBEC.PositionStatistics

/-!
# Complex trial amplitudes from a pair of unrestricted real Fourier sequences
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {f g : Amp N} {F G : FieldFn N}
    {b : Box} {E : ℝ} {U : Site → ℝ} {H : Torus b.N → ℝ}
    {u : State b.N} {A : FieldFn b.N}

def waveMix (F G : FieldFn N) : FieldFn N := fun X ↦ F X + Complex.I * G X

theorem mix_fc (hf : RealWave F f) (hg : RealWave G g) (k : Config N) :
    fc (waveMix F G) k = f k + Complex.I * (g k : ℂ) := by
  unfold waveMix
  rw [fc_add hf.lp (hg.lp.const_mul Complex.I),hf.formula,← hg.formula]
  simp only [fc,mul_left_comm _ Complex.I,integral_const_mul]

theorem mix_parts (hf : RealWave F f) (hg : RealWave G g) :
    realPart (fc (waveMix F G)) = f ∧ imagPart (fc (waveMix F G)) = g := by
  constructor <;> funext k <;> simp [realPart,imagPart,mix_fc hf hg]

theorem TestFloor.mixed (h : TestFloor b.side E (pairPotential b U - H))
    (hu : SiteKernel b U (green b.side)) (hc : Continuous H)
    {f g : Amp b.N} {F G : FieldFn b.N} (hf : RealWave F f) (hg : RealWave G g)
    (hs : BoxSmooth b.side F) (ht : BoxSmooth b.side G) :
    expect (waveMix F G) H ≤
      (form b.side f + form b.side g) - E * (mass f + mass g) := by
  have hx : BoxSmooth b.side (waveMix F G) := hs.add (ht.scale Complex.I)
  have hp := hx.form_domain b.side_pos
  obtain ⟨he,hj⟩ := mix_parts hf hg
  have hv : expect (waveMix F G) (pairPotential b U - H) =
      positionPotential b.side (waveMix F G) - expect (waveMix F G) H := by
    rw [← hu.expect hx]
    have hn : Continuous (fun X ↦ ‖waveMix F G X‖^2) := (hx.cont b.side_pos).norm.pow 2
    simp only [expect,Pi.sub_apply,sub_mul,integral_sub (int_times_cont hu.integrable hn)
      (int_times_cont (cont_int hc) hn)]
  have hh := h.2 _ hx
  rw [hv,hp.mass_eq,← hx.kin_eq b.side_pos,← add_sub_assoc,← positionForm,hp.form_eq,
    complexMass,complexForm,he,hj] at hh
  linarith only [hh]

theorem complex_mix (hf : RealWave F f) (hg : RealWave G g)
    {A : FieldFn N} (ha : MemLp A 2 volume)
    (hr : realPart (fc A) = f) (hi : imagPart (fc A) = g) :
    waveMix F G =ᵐ[volume] A := by
  refine fc_unique (hf.lp.add (hg.lp.const_mul Complex.I)) ha ?_
  funext k
  rw [mix_fc hf hg,← hr,← hi,realPart,imagPart,mul_comm Complex.I,Complex.re_add_im]

theorem TestFloor.domain_complex (h : TestFloor b.side E (pairPotential b U - H))
    (hu : SiteKernel b U (green b.side)) (hc : Continuous H)
    (hr : Domain b.side (realPart u)) (hi : Domain b.side (imagPart u))
    (ha : represents u A) :
    expect A H ≤ complexForm b.side u - E * complexMass u := by
  choose B hb hB using fun n ↦ (testCut_core b.side_pos (realPart u) n).smooth_rep b.side
  choose D hd hD using fun n ↦ (testCut_core b.side_pos (imagPart u) n).smooth_rep b.side
  obtain ⟨F,hF⟩ := hr.real_wave
  obtain ⟨G,hG⟩ := hi.real_wave
  obtain ⟨ha',he⟩ := represents_iff.mp ha
  have hI : Essential (fun _ : Torus b.N ↦ Complex.I) 1 :=
    ⟨aestronglyMeasurable_const,ae_of_all _ fun _ ↦ Complex.norm_I.le⟩
  have hx := (cut_strong hr hF hB).add ((cut_strong hi hG hD).mul hI)
  have ht := ((core_form_limit b.side_pos hr).add (core_form_limit b.side_pos hi)).sub
    (((core_mass hr).add (core_mass hi)).const_mul E)
  have hs := le_of_tendsto_of_tendsto' (hx.expect_limit hc) (ht.comp coreIndex_top)
    (fun r ↦ h.mixed hu hc (hB (coreIndex r)) (hD (coreIndex r)) (hb _) (hd _))
  have hw := complex_mix hF hG ha' (congrArg realPart he) (congrArg imagPart he)
  have hw' : expect (waveMix F G) H = expect A H := by
    refine integral_congr_ae ?_
    filter_upwards [hw] with X hX
    rw [hX]
  rw [← hw']
  exact hs

end CoulombBEC
