module

public import CoulombBEC.Wronskian

/-!
# Reflection and adjoints for square-integrable real Fourier amplitudes
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F G : FieldFn N} {f g : Amp N}

def RealCoeffs (F : FieldFn N) :=
  AEStronglyMeasurable F volume ∧ ∀ᵐ X, F (-X) = conj (F X)

theorem conjugate_lp (hf : MemLp F 2 volume) : MemLp (fun X ↦ conj (F X)) 2 volume :=
  hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun X ↦ by simp)

theorem torus_neg : (volume : Measure (Torus N)).IsNegInvariant := by
  have h1 : Measure.IsAddHaarMeasure (volume : Measure (Torus N)) := by infer_instance
  have h2 : Measure.Regular (volume : Measure (Torus N)) := by infer_instance
  infer_instance

attribute [local instance] torus_neg

theorem reflection_fc (F : FieldFn N) (x : Config N) :
    fc (fun X ↦ conj (F (-X))) x = conj (fc F x) := by
  rw [fc,fc,← integral_neg_eq_self (fun X ↦ character (-x) X * F X) volume,← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  dsimp only
  rw [character_inv,neg_neg,map_mul,← character_neg]

theorem RealWave.reality (h : RealWave F f) : RealCoeffs F := by
  have ht := conjugate_lp (h.lp.comp_measurePreserving (Measure.measurePreserving_neg volume))
  have he : fc (fun X ↦ conj (F (-X))) = fc F := by
    funext x
    rw [reflection_fc,h.formula,Complex.conj_ofReal]
  refine ⟨h.lp.aestronglyMeasurable,?_⟩
  filter_upwards [fc_unique ht h.lp he] with X hX
  change conj (F (-X)) = F X at hX
  simp [← hX]

theorem RealWave.square (h : RealWave F f) : Square f := by
  simpa [Square,h.formula] using (fourier_mass h.lp).summable

theorem Square.represent (hf : Square f) : ∃ F, RealWave F f := by
  have hh : Summable (fun k ↦ ‖embed f k‖^2) := by simpa [Square,embed] using hf
  obtain ⟨F,hF,he⟩ := fourier_exists hh
  exact ⟨F,hF,fun x ↦ congrFun he x⟩

theorem RealCoeffs.represent (h : RealCoeffs F) (hf : MemLp F 2 volume) :
    RealWave F (realPart (fc F)) := by
  have he : (fun X ↦ conj (F (-X))) =ᵐ[volume] F := by
    filter_upwards [h.2] with X hX
    simp [hX]
  refine ⟨hf,fun x ↦ Eq.symm (Complex.conj_eq_iff_re.mp ?_)⟩
  rw [← reflection_fc,fc_congr he]

theorem RealCoeffs.star (h : RealCoeffs F) : RealCoeffs (fun X ↦ conj (F X)) :=
  ⟨Complex.continuous_conj.comp_aestronglyMeasurable h.1,h.2.mono fun _ hx ↦ congrArg _ hx⟩

theorem RealCoeffs.mul (h : RealCoeffs F) (k : RealCoeffs G) :
    RealCoeffs (fun X ↦ F X * G X) := by
  refine ⟨h.1.mul k.1,?_⟩
  filter_upwards [h.2,k.2] with X hf hg
  rw [hf,hg,map_mul]

theorem RealCoeffs.add (h : RealCoeffs F) (k : RealCoeffs G) :
    RealCoeffs (fun X ↦ F X + G X) := by
  refine ⟨h.1.add k.1,?_⟩
  filter_upwards [h.2,k.2] with X hf hg
  rw [hf,hg,map_add]

theorem RealCoeffs.div (h : RealCoeffs F) (k : RealCoeffs G) :
    RealCoeffs (fun X ↦ F X / G X) := by
  refine ⟨h.1.div₀ k.1,?_⟩
  filter_upwards [h.2,k.2] with X hf hg
  rw [hf,hg,map_div₀]

theorem RealWave.integral_dot (hF : RealWave F f) (hG : RealWave G g) :
    (∫ X, conj (F X)*G X) = (dot f g : ℂ) := by
  rw [← (fourier_prod hF.lp hG.lp).tsum_eq,dot_eq,Complex.ofReal_tsum]
  simp only [hF.formula,hG.formula,Complex.conj_ofReal,Complex.ofReal_mul]

end CoulombBEC
