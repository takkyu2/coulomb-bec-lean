module

public import CoulombBEC.ForceDerivative

/-!
# Two resonant transfers recover the density mode with its exact coefficient
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {b : Box} {ℓ P : ℝ} {p : Wave}

def pairAt (p q : Wave) (f : Amp N) :=
  ∑ i : Fin N, ∑ j : Fin N, move (pairFreq p (i,j,q)) f

@[simp] theorem pairAt_flip (p q : Wave) (f : Amp N) : pairAt p (p-q) f = pairAt p q f := by
  unfold pairAt
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
    congrArg (fun v ↦ move v f) (pairFreq_reverse p (i,j,q))

theorem pairAt_zero (p : Wave) (f : Amp N) :
    pairAt p 0 f = (N:ℝ) • densityMode p f := by
  rw [density_move,smul_sum,pairAt]
  exact sum_congr rfl fun i _ ↦ by ext x; simp [Finset.sum_apply,pairFreq]

theorem pairAt_self (p : Wave) (f : Amp N) :
    pairAt p p f = (N:ℝ) • densityMode p f := by
  simpa only [sub_zero,pairAt_zero] using pairAt_flip p 0 f

theorem pairProbe_eq (p : Wave) (t : Finset Wave) (c : Wave → ℝ) (f : Amp N) :
    pairProbe p t c f = ∑ q ∈ t, c q • pairAt p q f := by
  simp only [pairProbe,probe,pairsOver,sum_product,pairAt,smul_sum]
  rw [sum_comm (s := t)]
  exact sum_congr rfl fun _ _ ↦ sum_comm

theorem forceCoeff_sum (b : Box) (P : ℝ) (p : Wave) (f : Amp b.N) :
    pairProbe p (forceBand b P p) (forceCoeff b.side P p) f =
    (2:ℝ) • pairProbe p (forceBand b P p) (projected b.side P p) f := by
  let F (z : Trio b.N) := projected b.side P p z.2.2 • move (pairFreq p z) f
  have he (z : Trio b.N) : forceCoeff b.side P p z.2.2 • move (pairFreq p z) f =
      F z + F (reversePair p z) := by
    simp only [F,pairFreq_reverse,forceCoeff,add_smul]
    rfl
  unfold pairProbe probe
  simp_rw [he]
  rw [sum_add_distrib,reverse_sum (p := p) (fun _ h ↦ band_flip h) F,← two_smul ℝ]

theorem oriented_ball (b : Box) (hP : 0 < P) (p : Wave) (f : Amp b.N) :
    pairProbe p (forceBand b P p) (projected b.side P p) f =
    pairProbe p (waveBall b P) (projected b.side P p) f := by
  rw [pairProbe_eq,pairProbe_eq]
  symm
  refine sum_subset (subset_union_left) fun q _ hq ↦ ?_
  rw [waveBall_mem] at hq
  rw [projected,forceTaper_support hP (le_of_not_ge hq),mul_zero,zero_smul]

def smoothForce (b : Box) (P : ℝ) (p : Wave) (f : Amp b.N) :=
  (1 / (b.N:ℝ)) • pairProbe p (waveBall b P) (projected b.side P p) f

theorem force_split (b : Box) (hP : 0 < P) (hp : p ≠ 0) (f : Amp b.N) :
    smoothForce b P p f = forceTaper b.side P p • densityMode p f + smoothRest b P p f := by
  have hn := b.num_pos
  have he := forceCoeff_sum b P p f
  rw [oriented_ball b hP,pairProbe_eq,← sum_erase_add _ _ (band_zero b P p),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨hp,band_p b P p⟩),pairAt_self,pairAt_zero] at he
  have ha : forceCoeff b.side P p p = forceTaper b.side P p := by
    simp [forceCoeff,projected_self b.side_pos P hp]
  have hz : forceCoeff b.side P p 0 = forceTaper b.side P p := by
    simp [forceCoeff,projected_self b.side_pos P hp]
  rw [ha,hz,← pairProbe_eq] at he
  rw [smoothForce,smoothRest,forceModes]
  ext x
  replace he := congrFun he x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he ⊢
  field_simp
  linarith only [he]

end CoulombBEC
