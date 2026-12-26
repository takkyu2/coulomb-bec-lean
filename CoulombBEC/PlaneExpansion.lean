module

public import CoulombBEC.PlaneMatrix

/-!
# The two commutators in a labelled box
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {L R : FieldFn N}

namespace WaveFrame

variable (A : WaveFrame ℓ f) (B : WaveFrame ℓ g)

def currentChange (p : Wave) (L R : FieldFn N) :=
  wavePair L (A.jetTotal p) + wavePair (B.jetTotal (-p)) R

def stressChange (p : Wave) (L R : FieldFn N) :=
  wavePair L (A.stressTotal p) - wavePair (B.stressTotal (-p)) R

theorem current_exp (hl : MemLp L 2 volume) (hr : MemLp R 2 volume) (p : Wave) :
    A.currentChange B p L R = ∑ i, ∑ a, (component ℓ (kick i p) a : ℂ) *
      A.firstForm B a (character (kick i p))
        ((component ℓ (kick i p) a:ℂ) • (character (kick i p) : FieldFn N)) L R := by
  have hm (D : WaveFrame ℓ f) (q : Wave) (i : Fin N) (a : Axis N) (_ : a ∈ univ) :=
    (D.jet_view (kick i q) a).lp.const_mul (component ℓ (kick i q) a:ℂ)
  have hn (i : Fin N) (a : Axis N) (_ : a ∈ univ) :=
    (B.jet_view (kick i (-p)) a).lp.const_mul (component ℓ (kick i (-p)) a:ℂ)
  unfold currentChange jetTotal
  rw [wavePair_sum hl (fun i _ ↦ memLp_finsetSum _ (hm A p i)),
    wavePair_sum_left hr (fun i _ ↦ memLp_finsetSum _ (hn i)),← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [wavePair_sum hl (hm A p i),wavePair_sum_left hr (hn i),← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [wavePair_smul,wavePair_real_left,kick_neg,component_opp,Complex.ofReal_neg,
    ← A.jet_diff B hl hr]
  ring

theorem stress_exp (hl : MemLp L 2 volume) (hr : MemLp R 2 volume) (p : Wave) :
    A.stressChange B p L R = ∑ i, ∑ a, ∑ c,
      ((component ℓ (kick i p) a:ℂ) * (component ℓ (kick i p) c:ℂ)) *
      A.secondForm B a c (character (kick i p))
        ((component ℓ (kick i p) a:ℂ) • (character (kick i p) : FieldFn N))
        ((component ℓ (kick i p) c:ℂ) • (character (kick i p) : FieldFn N)) L R := by
  have ht {u : Amp N} (D : WaveFrame ℓ u) (q : Wave) (i : Fin N) (a c : Axis N) (_ : c ∈ univ) :=
    (D.stress_view (kick i q) a c).lp.const_mul
      ((component ℓ (kick i q) a * component ℓ (kick i q) c : ℝ):ℂ)
  have hv {u : Amp N} (D : WaveFrame ℓ u) (q : Wave) (i : Fin N) (a : Axis N) (_ : a ∈ univ) :=
    memLp_finsetSum _ (ht D q i a)
  unfold stressChange stressTotal
  rw [wavePair_sum hl (fun i _ ↦ memLp_finsetSum _ (hv A p i)),
    wavePair_sum_left hr (fun i _ ↦ memLp_finsetSum _ (hv B (-p) i)),← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [wavePair_sum hl (hv A p i),wavePair_sum_left hr (hv B (-p) i)]
  simp_rw [fun a ↦ wavePair_sum hl (ht A p i a),fun c ↦ wavePair_sum_left hr (ht B (-p) i c)]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [wavePair_smul,wavePair_real_left,kick_neg,component_opp,component_opp,neg_mul_neg,
    Complex.ofReal_mul,Complex.ofReal_mul,← A.stress_diff B hl hr]
  ring

end WaveFrame

end CoulombBEC
