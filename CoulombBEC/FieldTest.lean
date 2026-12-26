module

public import CoulombBEC.SquareVariance
public import CoulombBEC.ObservedCurrent
public import CoulombBEC.ScaledTest
public import CoulombBEC.ElectricDerivative

/-!
# A test supported on large fields, with its shifted momentum and energy controlled
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {t : Finset Wave}
  {c : Wave → ℝ} {P : ℝ}

structure FieldTest (b : Box) (F : FieldFn b.N) (t : Finset Wave) (c : Wave → ℝ) where
  weight : Fin b.N → Torus b.N → ℝ
  value : Fin b.N → FieldFn b.N
  deriv : Fin b.N → Axis b.N → FieldFn b.N
  vector : Fin b.N → Amp b.N
  cut : ∀ i, ScaledTest b.side b.N (fieldValue t c i) (fieldDerivative b.side t c i)
    (weight i) (value i) (deriv i)
  wave : ∀ i, RealWave (fun X ↦ value i X * F X) (vector i)
  domain : ∀ i, Domain b.side (vector i)

theorem RealWave.field_test (hF : RealWave F ψ) (hf : Domain b.side ψ)
    (t : Finset Wave) (c : Wave → ℝ) : Nonempty (FieldTest b F t c) := by
  choose s V dV test using fun i ↦ (field_observable b.side t c i).scaled_test b.num_pos
  choose v hd hw using fun i ↦ (test i).obs.real_wave hf hF
  exact ⟨⟨s,V,dV,v,test,hw,hd⟩⟩

variable (k : FieldTest b F t c)

theorem FieldTest.dirichlet (h : Ground b ψ) (hF : RealWave F ψ)
    (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (ht : underRadius b.side P t) (hP : 0 < P)
    (hc : ∀ q ∈ t, c q ^ 2 ≤ green b.side q) :
    (∑ i, (shiftForm b.side (form b.side ψ) (k.vector i) (k.vector i) +
      fieldConstant * mass (k.vector i))) ≤
    9 * ((b.N:ℝ)^2 * b.volume * fieldDirichlet P) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.electric_form hl hd ht hP hc)
    (show (0:ℝ) ≤ 9 by norm_num))
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ (k.cut i).form_bound h hF (field_observable b.side t c i)
    (hF.tagged t c i) (k.wave i)

def FieldTest.cost := ∑ i, expect F (fun X ↦ k.weight i X * ‖fieldValue t c i X‖^2)

theorem FieldTest.cost_eq (h : Ground b ψ) (hF : RealWave F ψ) :
    k.cost = ∑ i, dot (k.vector i) (taggedField t c ψ i) :=
  sum_congr rfl fun i _ ↦ ((k.cut i).pair F).symm.trans (RealWave.pairing_eq hF.lp
    (k.cut i).obs.cont.1 (field_observable b.side t c i).cont.1 (k.domain i) (h.1.tagged t c i)
    (k.wave i) (hF.tagged t c i))

theorem field_sub_current (ℓ : ℝ) {N : ℕ} (t : Finset Wave) (c : Wave → ℝ) (f : Amp N)
    (i : Fin N) :
    taggedField t c f i - taggedCurrent ℓ t c f i = onSites t (diffModes ℓ c f) i := by
  ext x
  simp only [taggedField,onSites,taggedCurrent,Pi.sub_apply,Finset.sum_apply,modeField,
    diffModes,currentDiff,switched,move,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun p _ ↦ by ring

theorem FieldTest.compare (h : Ground b ψ) (hF : RealWave F ψ)
    (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (ht : underRadius b.side P t) (hP : 0 < P)
    (hz : 0 ∉ t) (hc : ∀ q ∈ t, c q ^ 2 ≤ green b.side q) (R : ℝ) :
    2 * R * (k.cost - ∑ i, dot (k.vector i) (taggedCurrent b.side t c ψ i)) ≤
      9 * ((b.N:ℝ)^2 * b.volume * fieldDirichlet P) + 16 * b.N * R^2 *
        (b.N * b.volume * diffLoad P b.density (chargeError b ψ)) := by
  have hy := h.bottom.trace_dual hl hd (t := t) (fun p _ ↦ h.diff_domain c p) k.domain R
  have hd' (i : Fin b.N) : Domain b.side (taggedCurrent b.side t c ψ i) :=
    Domain.sum _ fun p _ ↦ ((h.eigen.regular.current p).move _).scalar _
  rw [k.cost_eq h hF,← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (hy.trans
    (add_le_add (k.dirichlet h hF hl hd ht hP hc)
      (mul_le_mul_of_nonneg_left (h.diff_load hd ht hP hz hc) (by positivity))))
  congr 1
  exact sum_congr rfl fun i _ ↦ by
    rw [← dot_sub (k.domain i) (h.1.tagged t c i) (hd' i),field_sub_current]

end CoulombBEC
