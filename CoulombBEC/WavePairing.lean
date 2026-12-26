module

public import CoulombBEC.Expected

/-!
# Fourier realization of multiplication by an observable
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F G U V : FieldFn N} {f g : Amp N} {ℓ : ℝ}

structure RealWave (F : FieldFn N) (f : Amp N) : Prop where
  lp : MemLp F 2 volume
  formula : ∀ k, fc F k = (f k:ℂ)

theorem Domain.real_wave (hf : Domain ℓ f) : ∃ F, RealWave F f := by
  obtain ⟨F,hF,he,-,-⟩ := field_of_domain hf
  exact ⟨F,hF.1,fun k ↦ congrFun he k⟩

theorem RealWave.mass_eq (h : RealWave F f) : normSq F = mass f := by
  simpa [mass,h.formula] using (fourier_mass h.lp).tsum_eq.symm

theorem RealWave.unique (h : RealWave F f) (k : RealWave F g) : f = g :=
  funext fun x ↦ Complex.ofReal_injective ((h.formula x).symm.trans (k.formula x))

theorem RealWave.add (h : RealWave F f) (k : RealWave G g) :
    RealWave (fun X ↦ F X + G X) (f+g) := by
  refine ⟨h.lp.add k.lp,fun x ↦ ?_⟩
  rw [fc_add h.lp k.lp,h.formula,k.formula,Pi.add_apply,Complex.ofReal_add]

theorem RealWave.scale (h : RealWave F f) (r : ℝ) :
    RealWave (fun X ↦ (r:ℂ) * F X) (r • f) := by
  refine ⟨h.lp.const_mul _,fun k ↦ ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,← h.formula]
  simp only [fc,mul_left_comm _ (r:ℂ),integral_const_mul]

theorem RealWave.move (h : RealWave F f) (u : Config N) :
    RealWave (fun X ↦ character (-u) X * F X) (move u f) :=
  ⟨character_mul h.lp _,fun k ↦ (fc_modulate F u k).trans (h.formula _)⟩

theorem RealWave.mul_scale (h : RealWave (fun X ↦ U X * F X) f) (r : ℝ) :
    RealWave (fun X ↦ (r:ℂ) * U X * F X) (r • f) := by
  simpa only [mul_assoc] using h.scale r

theorem RealWave.mul_add (h : RealWave (fun X ↦ U X * F X) f)
    (k : RealWave (fun X ↦ V X * F X) g) :
    RealWave (fun X ↦ (U X + V X) * F X) (f+g) := by
  simpa only [add_mul] using h.add k

theorem Observable.real_wave {dU : Axis N → FieldFn N} (hu : Observable ℓ U dU)
    (hf : Domain ℓ f) (h : RealWave F f) :
    ∃ g, Domain ℓ g ∧ RealWave (fun X ↦ U X * F X) g := by
  induction hu with
  | phase v => exact ⟨_,hf.move v,h.move v⟩
  | scale r _ ih =>
    obtain ⟨g,hg,hG⟩ := ih
    exact ⟨_,hg.scalar r,hG.mul_scale r⟩
  | add _ _ ih ik =>
    obtain ⟨g,hg,hG⟩ := ih
    obtain ⟨w,hw,hW⟩ := ik
    exact ⟨_,hg.add hw,hG.mul_add hW⟩

theorem RealWave.norm_mul (h : RealWave (fun X ↦ U X * F X) f) :
    expect F (fun X ↦ ‖U X‖^2) = mass f := by
  rw [← h.mass_eq,normSq,expect]
  exact integral_congr_ae (ae_of_all _ fun X ↦ by simp only [_root_.norm_mul,mul_pow])

theorem RealWave.pairing_eq (hF : MemLp F 2 volume) (hU : Continuous U) (hV : Continuous V)
    (hf : Domain ℓ f) (hg : Domain ℓ g) (h : RealWave (fun X ↦ U X * F X) f)
    (k : RealWave (fun X ↦ V X * F X) g) : pairing F U V = dot f g := by
  have hx : pairing F (fun X ↦ U X + V X) (fun X ↦ U X + V X) = mass (f+g) := by
    rw [pairing_self,(h.mul_add k).norm_mul]
  rw [pairing_add (U := fun X ↦ U X + V X) hF (hU.add hV) hU hV,pairing_swap _ _ U,pairing_swap _ _ V,
    pairing_add hF hU hU hV,pairing_add hF hV hU hV,pairing_self,pairing_self,
    h.norm_mul,k.norm_mul,pairing_swap _ V U,mass_add hf hg] at hx
  linarith only [hx]

end CoulombBEC
