module

public import CoulombBEC.PositionLaw

/-!
# Simultaneous rare events with a finite choice of witnesses per site
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {N : ℕ} {F : FieldFn N} {ψ : Amp N}

theorem RealWave.law_finite (hF : RealWave F ψ) : IsFiniteMeasure (positionLaw F) := by
  constructor
  rw [positionLaw_apply hF MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

theorem RealWave.prob_event (hF : RealWave F ψ) {A : Set (Torus N)} (ha : MeasurableSet A) :
    (positionLaw F).real A = ∫ X in A, ‖F X‖^2 := by
  rw [measureReal_def,positionLaw_apply hF ha,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

variable {Q I Ω : Type} [Fintype Q] [Fintype I] {c d : ℝ}

theorem many_same [Nonempty I] [DecidableEq I] (f : Q → I) :
    ∃ j, Fintype.card Q ≤ Fintype.card I * (univ.filter fun q ↦ f q = j).card := by
  have he : ∑ j, (univ.filter fun q ↦ f q = j).card = Fintype.card Q := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  obtain ⟨j,hj,hm⟩ := exists_max_image univ (fun k ↦ (univ.filter fun q ↦ f q = k).card)
    univ_nonempty
  refine ⟨j,?_⟩
  rw [← he]
  exact (sum_le_sum hm).trans_eq (by simp)

def witnessRate (n : ℕ) (c : ℝ) := c / (2*n)
def witnessScale (n : ℕ) (c : ℝ) := n / witnessRate n c

theorem witnessRate_pos {n : ℕ} (hn : 0 < n) (hc : 0 < c) : 0 < witnessRate n c :=
  div_pos hc (by positivity)

theorem witnessScale_pos {n : ℕ} (hn : 0 < n) (hc : 0 < c) : 0 < witnessScale n c :=
  div_pos (by positivity) (witnessRate_pos hn hc)

theorem witness_multiple {k n l : ℕ} (hn : 0 < n) (hc : 0 < c) (hd : 0 < d)
    (h : k ≤ n*l) : 2*witnessRate n c*d*k ≤ c*d*l := by
  have he : (k:ℝ) ≤ n*(l:ℝ) := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_left he
    (mul_pos (mul_pos zero_lt_two (witnessRate_pos hn hc)) hd).le).trans_eq ?_
  unfold witnessRate
  have : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem rare_alternatives [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Nonempty I] [Nonempty Q] (hc : 0 < c) (hd : witnessScale (Fintype.card I) c ≤ d)
    (B : Q → I → Ω → Prop) (D : Set Ω) (he : ∀ x ∈ D, ∀ q, ∃ i, B q i x)
    (ht : ∀ (j : I) (s : Finset Q), s.Nonempty →
      μ.real {x | ∀ q ∈ s, B q j x} ≤ Real.exp (-(c*d*s.card))) :
    μ.real D ≤ Real.exp (-(witnessRate (Fintype.card I) c*d*Fintype.card Q)) := by
  classical
  let W := fun f : Q → I ↦ {x | ∀ q, B q (f q) x}
  let n := Fintype.card I
  let k := Fintype.card Q
  let r := witnessRate n c
  have hn : 0 < n := Fintype.card_pos
  have hk : 0 < k := Fintype.card_pos
  have hr : 0 < r := witnessRate_pos hn hc
  have h₀ := (witnessScale_pos hn hc).trans_le hd
  have hW (f : Q → I) : μ.real (W f) ≤ Real.exp (-(2*r*d*k)) := by
    obtain ⟨j,hj⟩ := many_same f
    let s := univ.filter fun q ↦ f q = j
    have hs : s.Nonempty := by
      apply card_pos.mp
      by_contra! h
      have hh : k ≤ n * s.card := hj
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at hh
      omega
    refine (measureReal_mono (show W f ⊆ {x | ∀ q ∈ s, B q j x} by
      intro x hx q hq
      rw [← (mem_filter.mp hq).2]
      exact hx q)).trans ((ht j s hs).trans ?_)
    exact Real.exp_le_exp.mpr (neg_le_neg (witness_multiple hn hc h₀ hj))
  have hu : D ⊆ ⋃ f, W f := by
    intro x hx
    choose f hf using he x hx
    exact Set.mem_iUnion.mpr ⟨f,hf⟩
  refine ((measureReal_mono hu).trans (measureReal_iUnion_fintype_le W)).trans
    ((sum_le_sum fun f _ ↦ hW f).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]
  have h₁ : (n:ℝ) ≤ Real.exp (r*d) := by
    have hv : (n:ℝ) ≤ d*r := (div_le_iff₀ hr).mp hd
    linarith only [hv,Real.add_one_le_exp (r*d)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ k)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  change _ = Real.exp (-(r*d*k))
  congr 1
  ring

end CoulombBEC
