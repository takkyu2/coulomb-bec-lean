module

public import CoulombBEC.Marginal
public import CoulombBEC.PacketSchur

/-!
# A heat comparison from the marginal inequality, with correlations kept in one quadratic form
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

variable {ι : Type*} {N : ℕ} {b : Box} {f : Amp b.N}

def subsetEnergy (ℓ : ℝ) (I : Finset (Fin N)) (x : Config N) :=
  ∑ i ∈ I, energy ℓ (x i)

theorem carried.energy {I : Finset (Fin N)} {x : Config N} (hx : carried I x) (ℓ : ℝ) :
    subsetEnergy ℓ I x = free ℓ x := by
  exact sum_subset (subset_univ _) fun i _ hi ↦ by simp [hx i hi]

def overlapGram (u : ι → Config N) (f : Amp N) :=
  fun i j ↦ dot (move (u i) f) (move (u j) f)

theorem overlapGram_eq {ℓ : ℝ} {g : Amp N} (hg : Domain ℓ g) (s : Finset ι)
    (u : ι → Config N) (c : ι → ℝ) :
    testGram s (overlapGram u g) c = mass (probe s u c g) := by
  rw [← dot_self,probe_dot hg]
  rfl

theorem heat_gram_le {ℓ : ℝ} (hℓ : 0 < ℓ) (s : Finset ι) (I : Finset (Fin N))
    (u : ι → Config N) (A : ι → ι → ℝ) (r : ℝ)
    (h : ∀ c, 0 ≤ testGram s (fun i j ↦ (r - subsetEnergy ℓ I (u j-u i)) * A i j) c)
    (c : ι → ℝ) :
    testGram s A c ≤ exp r * testGram s (maskSet ℓ 1 I u A) c := by
  let B (i j : ι) := (r - subsetEnergy ℓ I (u j-u i)) * A i j
  let g (t : ℝ) := exp (t*r) * testGram s (maskSet ℓ t I u A) c
  have hd (t : ℝ) : HasDerivAt g (exp (t*r) * testGram s (maskSet ℓ t I u B) c) t := by
    unfold g testGram
    simp only [mul_sum]
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    let x := subsetEnergy ℓ I (u j - u i)
    have hz := ((hasDerivAt_id' t).mul_const r).exp
    have hx := (((hasDerivAt_id' t).neg.mul_const x).exp.const_mul (A i j)).const_mul
      (c i * c j)
    convert hz.mul hx using 1
    · funext a
      simp only [Pi.mul_apply,Pi.neg_apply,subsetEnergy,x,Pi.sub_apply,maskSet]
    · simp only [Pi.neg_apply,maskSet,B,x,subsetEnergy,Pi.sub_apply]
      ring
  have hm : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact mul_nonneg (exp_pos _).le (maskSet_pos hℓ ht.1 s I u B h c)
  simpa [g,testGram,maskSet] using
    hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

theorem Ground.marginal_flow (h : Ground b f) (hl : 1 ≤ b.side)
    (I : Finset (Fin b.N)) (s : Finset ι) {u : ι → Config b.N}
    (hu : ∀ i ∈ s, carried I (u i)) (c : ι → ℝ) :
    mass (probe s u c f) ≤ exp (marginalCost I.card) *
      testGram s (maskSet b.side 1 I u (overlapGram u f)) c := by
  rw [← overlapGram_eq h.1]
  refine heat_gram_le b.side_pos s I u _ _ (fun a ↦ ?_) c
  have hh := h.marginal hl I s hu a
  have he : 0 ≤ ∑ x ∈ taggedAxes I, mass (probe s u a (momentum b.side x f)) :=
    sum_nonneg fun _ _ ↦ mass_nonneg _
  rw [← overlapGram_eq h.1] at hh
  have hb := (le_add_of_nonneg_right (show 0 ≤ 2 *
    ∑ x ∈ taggedAxes I, mass (probe s u a (momentum b.side x f)) by positivity)).trans hh
  rw [← sub_nonneg] at hb
  simp only [testGram,overlapGram,mul_sum,← sum_sub_distrib] at hb
  refine hb.trans_eq ?_
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  simp only [((hu j hj).sub (hu i hi)).energy,overlapGram]
  ring

end CoulombBEC
