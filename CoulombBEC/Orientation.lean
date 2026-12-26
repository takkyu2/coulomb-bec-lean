module

public import CoulombBEC.Fatou

/-!
# Reality and absence of nodes almost everywhere for the canonical ground state
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F : FieldFn N} {f : Amp N}

theorem RealWave.conjugate (h : RealWave F f) :
    RealWave (fun X ↦ conj (F X)) (reflect f) := by
  refine ⟨conjugate_lp h.lp,fun k ↦ ?_⟩
  rw [show (reflect f k:ℂ) = conj (fc F (-k)) by rw [h.formula,Complex.conj_ofReal]; rfl,
    fc,fc,← integral_conj,neg_neg]
  simp only [map_mul,character_neg]

variable {b : Box} {ψ : Amp b.N} {A : FieldFn b.N}

theorem Ground.position_min (h : Ground b ψ) (ha : RealWave A ψ) :
    PositionMin b (form b.side ψ) A := by
  have he : fc A = CoulombBEC.embed ψ := funext ha.formula
  have hr : FiniteEnergy b.side A :=
    ⟨ha.lp, by
      simp only [ha.formula,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact h.1.2⟩
  refine ⟨hr,?_⟩
  rw [hr.form_eq,he,complexForm,real_embed,imag_embed,form_zero,add_zero,ha.mass_eq,h.2.2.1,mul_one]

theorem Ground.nonvanishing (h : Ground b ψ) (ha : RealWave A ψ) :
    ∀ᵐ X, A X ≠ 0 := by
  have hab : PositionMin b (form b.side ψ) (liftR (fun X ↦ ‖A X‖)) := by
    refine (h.bottom.split (h.position_min ha)
      (G := liftR (fun X ↦ ‖A X‖)) ha.lp.norm.ofReal
      (H := fun _ ↦ 0) (MemLp.zero ..) ?_ ?_).1
    · intro X Y
      simp only [liftR,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sub_self,
        norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) _
    · intro X
      simp [liftR]
  have hp : ¬ ∀ᵐ X, ‖A X‖ ≤ 0 := by
    intro hm
    have hh : normSq A = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hm] with X hx
      simp [norm_le_zero_iff.mp hx]
    rw [ha.mass_eq,h.2.2.1] at hh
    exact one_ne_zero hh
  exact (h.bottom.positive hab hp).mono fun _ hx ↦ norm_pos_iff.mp hx

theorem Ground.real_position (h : Ground b ψ) (ha : RealWave A ψ) :
    ∀ᵐ X, conj (A X) = A X := by
  apply fc_unique ha.conjugate.lp ha.lp
  funext k
  rw [ha.conjugate.formula,h.even,ha.formula]

theorem Ground.imag_momentum (h : Ground b ψ) {i : Axis b.N}
    (ha : RealWave A (momentum b.side i ψ)) : ∀ᵐ X, conj (A X) = -A X := by
  have hh := ha.scale (-1)
  have he : reflect (momentum b.side i ψ) = (-1 : ℝ) • momentum b.side i ψ := by
    funext k
    have hk : ψ (-k) = ψ k := congrFun h.even k
    simp [reflect,momentum,component,hk]
  have hu : fc (fun X ↦ conj (A X)) = fc (fun X ↦ ((-1:ℝ):ℂ)*A X) := by
    funext k
    rw [ha.conjugate.formula,he,hh.formula]
  filter_upwards [fc_unique ha.conjugate.lp hh.lp hu] with X hx
  simpa using hx

end CoulombBEC
