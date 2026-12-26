module

public import CoulombBEC.TailForceDerivative

/-!
# Resonant density term of the radial long-range force
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {f g : Amp b.N} {p : Wave}

theorem finitePair_sum (b : Box) (R P : ℝ) (p : Wave) (f : Amp b.N) :
    pairProbe p (forceBand b P p) (finitePair b.side R P p) f =
    (2:ℝ) • pairProbe p (forceBand b P p) (finiteProj b.side R P p) f := by
  let F (z : Trio b.N) := finiteProj b.side R P p z.2.2 • move (pairFreq p z) f
  have he (z : Trio b.N) : finitePair b.side R P p z.2.2 • move (pairFreq p z) f =
      F z + F (reversePair p z) := by
    simp only [F,pairFreq_reverse,finitePair,add_smul]
    rfl
  unfold pairProbe probe
  simp_rw [he]
  rw [sum_add_distrib,reverse_sum (p := p) (fun _ h ↦ band_flip h) F,← two_smul ℝ]

theorem finite_oriented (b : Box) (R P : ℝ) (p : Wave) (f : Amp b.N) :
    pairProbe p (forceBand b P p) (finiteProj b.side R P p) f =
    pairProbe p (waveBall b P) (finiteProj b.side R P p) f := by
  rw [pairProbe_eq,pairProbe_eq]
  symm
  refine sum_subset (subset_union_left) fun q _ hq ↦ ?_
  rw [waveBall_mem] at hq
  rw [finiteProj,finiteFactor,ite_eq_right hq,mul_zero,zero_smul]

def finiteForce (b : Box) (R P : ℝ) (p : Wave) (f : Amp b.N) :=
  (1 / (b.N:ℝ)) • pairProbe p (waveBall b P) (finiteProj b.side R P p) f

theorem finite_split (b : Box) (R P : ℝ) (hp : p ≠ 0) (f : Amp b.N) :
    finiteForce b R P p f = finiteFactor b.side R P p • densityMode p f + finiteRest b R P p f := by
  have hn := b.num_pos
  have he := finitePair_sum b R P p f
  rw [finite_oriented b R P,pairProbe_eq,← sum_erase_add _ _ (band_zero b P p),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨hp,band_p b P p⟩),pairAt_self,pairAt_zero] at he
  have ha : finitePair b.side R P p p = finiteFactor b.side R P p := by
    simp [finitePair,finiteProj_self b.side_pos R P hp]
  have hz : finitePair b.side R P p 0 = finiteFactor b.side R P p := by
    simp [finitePair,finiteProj_self b.side_pos R P hp]
  rw [ha,hz,← pairProbe_eq] at he
  rw [finiteForce,finiteRest,forceModes]
  ext x
  replace he := congrFun he x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he ⊢
  field_simp
  linarith only [he]

theorem finite_product (hf : Domain b.side f) (hg : Domain b.side g)
    (R P : ℝ) (p : Wave) :
    (∑' q, finiteFactor b.side R P q * (green b.side q * forceProduct b.side p q f g / (4*b.N))) =
    dot g (finiteForce b R P p f) := by
  have hn := b.num_pos
  rw [tsum_eq_sum (s := waveBall b P) (fun q hq ↦ by
    rw [waveBall_mem] at hq
    rw [finiteFactor,ite_eq_right hq,zero_mul])]
  rw [finiteForce,dot_mul,pairProbe_eq,dot_sum _ hg (fun q _ ↦ (hf.pairAt p q).scalar _)]
  let F (q : Wave) := finiteProj b.side R P p q * dot g (pairAt p q f)
  have he (q : Wave) : finiteFactor b.side R P q *
      (green b.side q * forceProduct b.side p q f g / (4*b.N)) =
      (F q + F (-q)) / (2 * b.N) := by
    unfold F
    rw [force_product_eq hf hg,finiteProj_neg,finiteProj,projectionK,green]
    ring
  simp only [he,← sum_div,sum_add_distrib,sum_flip_ball,dot_mul]
  unfold F
  field_simp
  ring

end CoulombBEC
