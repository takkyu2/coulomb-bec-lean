module

public import CoulombBEC.StrongProduct

/-!
# Coordinate derivatives in the graph of the self-adjoint momentum
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {L : ShiftLine N} {F G H U : FieldFn N}
    {A B : ℝ → FieldFn N}
variable {P Q : FieldFn N}

def Derivative (L : ShiftLine N) (F P : FieldFn N) :=
  MemLp F 2 volume ∧ Strong (stepQuot L F) P

theorem delta_adjoint (hf : MemLp F 2 volume) (hg : MemLp G 2 volume) (L : ShiftLine N) (t : ℝ) :
    wavePair (stepQuot L F t) (fun X ↦ G (X + L.shift t)) =
      wavePair F (stepQuot L G t) := by
  let y := L.shift t
  have ha : Integrable (fun X ↦ conj (F X)*G X) volume :=
    (conjugate_lp hf).integrable_mul hg
  have hb : Integrable (fun X ↦ conj (F X)*G (X+y)) volume :=
    (conjugate_lp hf).integrable_mul (translate_norm hg y)
  have hc : Integrable (fun X ↦ conj (F (X+y))*G (X+y)) volume :=
    (conjugate_lp (translate_norm hf y)).integrable_mul (translate_norm hg y)
  have hh (X) : conj (stepQuot L F t X)*G (X+y) =
      (Complex.I * (t:ℂ))⁻¹ * (conj (F X)*G (X+y) - conj (F (X+y))*G (X+y)) := by
    simp only [stepQuot,map_mul,map_inv₀,map_sub,Complex.conj_I,Complex.conj_ofReal,
      neg_mul,inv_neg,y]
    ring
  have hk (X) : conj (F X)*stepQuot L G t X =
      (Complex.I * (t:ℂ))⁻¹ * (conj (F X)*G (X+y) - conj (F X)*G X) := by
    unfold stepQuot
    dsimp only [y]
    ring
  change wavePair _ (fun X ↦ G (X + y)) = _
  unfold wavePair
  simp only [hh,hk,integral_const_mul]
  rw [integral_sub hb hc,integral_sub hb ha,
    integral_add_right_eq_self (fun X ↦ conj (F X)*G X) y]

theorem Derivative.ibp (hf : Derivative L F P) (hg : Derivative L G Q) :
    wavePair P G = wavePair F Q := by
  apply tendsto_nhds_unique (hf.2.pair (strong_translate hg.1 L))
  exact ((Strong.fixed hf.1).pair hg.2).congr' (Eventually.of_forall fun t ↦
    (delta_adjoint hf.1 hg.1 L t).symm)

theorem RealWave.derivative {f : Amp N} (h : RealWave F f) (hp : RealWave P (slopeAmp L f)) : Derivative L F P :=
  ⟨h.lp,Strong.step h hp⟩

end CoulombBEC
