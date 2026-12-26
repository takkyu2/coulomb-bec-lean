module

public import CoulombBEC.ForceCommutator

/-!
# Removal of the transfer cutoff against every H¹ test
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {f g : Amp b.N} {P : ℝ}

theorem forceForm_sum (hf : Regular b.side f) (hg : Domain b.side g) (p : Wave) :
    HasSum (fun q ↦ green b.side q * forceProduct b.side p q f g / (4*b.N))
      (forceForm b p f g) := by
  have hx := interaction_summable b.side_pos (hf.current p) hg (abs_green_le _)
  have hy := Summable.of_abs (regular_summable hf (hg.current (-p)))
  simp only [forceForm,interaction,← add_div,forceProduct,mul_add]
  exact (hx.hasSum.add hy.hasSum).div_const _

theorem taper_limit (ℓ : ℝ) (q : Wave) :
    Tendsto (fun P ↦ forceTaper ℓ P q) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := energy ℓ q)).div_atTop
    (tendsto_pow_atTop (n := 2) (by decide) : Tendsto (fun x : ℝ ↦ x^2) atTop atTop)
  simpa only [forceTaper,sub_zero,max_eq_right zero_le_one] using
    (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := (1:ℝ))).sub ht)

theorem tapered_product (hf : Domain b.side f) (hg : Domain b.side g)
    (hP : 0 < P) (p : Wave) :
    (∑' q, forceTaper b.side P q * (green b.side q * forceProduct b.side p q f g / (4*b.N))) =
    dot g (smoothForce b P p f) := by
  have hn := b.num_pos
  rw [tsum_eq_sum (s := waveBall b P) (fun q hq ↦ by
    rw [waveBall_mem] at hq
    rw [forceTaper_support hP (le_of_not_ge hq),zero_mul])]
  rw [smoothForce,dot_mul,pairProbe_eq,dot_sum _ hg (fun q _ ↦ (hf.pairAt p q).scalar _)]
  let F (q : Wave) := projected b.side P p q * dot g (pairAt p q f)
  have he (q : Wave) : forceTaper b.side P q *
      (green b.side q * forceProduct b.side p q f g / (4*b.N)) =
      (F q + F (-q)) / (2 * b.N) := by
    unfold F
    rw [force_product_eq hf hg,projected_neg,projected,projectionK,green]
    ring
  simp only [he,← sum_div,sum_add_distrib,sum_flip_ball,dot_mul]
  unfold F
  field_simp
  ring

theorem force_limit (hf : Regular b.side f) (hg : Domain b.side g) (p : Wave) :
    Tendsto (fun P ↦ dot g (smoothForce b P p f)) atTop (𝓝 (forceForm b p f g)) := by
  have hh := forceForm_sum hf hg p
  let A (q : Wave) := green b.side q * forceProduct b.side p q f g / (4*b.N)
  have ht : Tendsto (fun P ↦ ∑' q, forceTaper b.side P q * A q) atTop (𝓝 (∑' q, A q)) := by
    refine tendsto_tsum_of_dominated_convergence hh.summable.norm (fun q ↦ ?_)
      (Eventually.of_forall fun P q ↦ ?_)
    · simpa only [one_mul] using (taper_limit b.side q).mul_const (A q)
    · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (forceTaper_bounds _ _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (forceTaper_bounds _ _ _).2
  rw [show (∑' q, A q) = forceForm b p f g from hh.tsum_eq] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun _ hP ↦ tapered_product hf.domain hg hP p)

theorem pairAt_density (p q : Wave) {N : ℕ} (u : Amp N) :
    pairAt p q u = densityMode (p-q) (densityMode q u) := by
  rw [density_pair,pairAt]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [pairFreq,transfer,sub_eq_add_neg,kick_add,kick_neg]
  abel

theorem Boson.pairProbe {N : ℕ} {u : Amp N} (hf : Boson u) (p : Wave) (t : Finset Wave)
    (c : Wave → ℝ) : Boson (CoulombBEC.pairProbe p t c u) := by
  rw [pairProbe_eq]
  intro σ x
  rw [Finset.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [pairAt_density]
  exact (((hf.density _).density _).scalar _) σ x

theorem Boson.smoothRest (hf : Boson f) (P : ℝ) (p : Wave) :
    Boson (CoulombBEC.smoothRest b P p f) := (hf.pairProbe _ _ _).scalar _

theorem rest_limit (hf : Regular b.side f) (hg : Domain b.side g) {p : Wave} (hp : p ≠ 0) :
    Tendsto (fun P ↦ dot g (smoothRest b P p f)) atTop
      (𝓝 (forceForm b p f g - dot g (densityMode p f))) := by
  have ht := (force_limit hf hg p).sub ((taper_limit b.side p).mul_const
    (dot g (densityMode p f)))
  rw [one_mul] at ht
  refine ht.congr' ((eventually_gt_atTop 0).mono fun P hP ↦ ?_)
  rw [force_split b hP hp,dot_add hg ((hf.domain.density p).scalar _)
    (hf.domain.smoothRest P p),dot_mul]
  ring

end CoulombBEC
