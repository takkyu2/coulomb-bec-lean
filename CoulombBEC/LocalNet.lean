module

public import CoulombBEC.ThirdControl

/-!
# A single finite set of small probes controls every fixed-radius oscillation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {T A M r : ℝ} {F : Space → ℝ}

structure ProbeNet (t : Finset Space) : Prop where
  size : ∀ y ∈ t, ‖y‖ ≤ 1/8
  dense : ∀ x : Space, ‖x‖ ≤ 1/8 → ∃ y ∈ t, ‖x-y‖ ≤ 1/512

theorem probeNet_exists : ∃ t, ProbeNet t := by
  obtain ⟨s,hs,hf,hc⟩ := (isCompact_closedBall (0:Space) (1/8)).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/512)
  refine ⟨hf.toFinset,fun y hy ↦ ?_,fun x hx ↦ ?_⟩
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hs (hf.mem_toFinset.mp hy)
  have hx' : x ∈ Metric.closedBall (0:Space) (1/8) := by
    rwa [Metric.mem_closedBall,dist_zero_right]
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hc hx')
  obtain ⟨hys,ht⟩ := Set.mem_iUnion.mp hy
  rw [Metric.mem_ball,dist_eq_norm] at ht
  exact ⟨y,hf.mem_toFinset.mpr hys,ht.le⟩

theorem ThirdControl.from_net (h : ThirdControl T A F) (hc : Continuous F)
    {t : Finset Space} (ht : ProbeNet t) (hm : 0 ≤ M)
    (hh : ∀ y ∈ t, |F y-F 0| ≤ M) : oscillates F (1/8) (2*(M+A)) := by
  have hne : (Metric.closedBall (0:Space) (1/8)).Nonempty :=
    ⟨0,by rw [Metric.mem_closedBall,dist_self]; norm_num⟩
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall (0:Space) (1/8)).exists_isMaxOn
    hne (hc.sub (continuous_const (y:=F 0))).abs.continuousOn
  have h₀ : oscillates F (1/8) |F x-F 0| := fun u hu ↦
    hmax (a:=u) (by rwa [Metric.mem_closedBall,dist_zero_right])
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  obtain ⟨y,hy,he⟩ := ht.dense x hx
  have hb := h.doubling (by linarith only [h.size] : (1:ℝ)/8 ≤ T) h₀
  have hg := h.chain (by linarith only [h.size]) hb 3 y (x-y)
    (by linarith only [he,ht.size y hy])
  rw [show y+(x-y)=x by abel] at hg
  have hw : |F x-F 0| ≤ 2*(M+A) := by
    linarith only [hg,hm,h.budget,hh y hy,abs_sub_le (F x) (F y) (F 0)]
  exact fun u hu ↦ (h₀ u hu).trans hw

def netOrder (T : ℝ) := if h : 1 ≤ T then
  Classical.choose (exists_nat_pow_near (show 1 ≤ 8*T by linarith) (by norm_num : (1:ℝ)<2))
  else 0

def netFactor (T : ℝ) := (5:ℝ)^(netOrder T+1) * 2

theorem netFactor_pos (T : ℝ) : 0 < netFactor T := by unfold netFactor; positivity

theorem ThirdControl.propagate (h : ThirdControl T A F) (hm : A ≤ M)
    (hh : oscillates F (1/8) M) (n : ℕ) (hn : (2:ℝ)^n ≤ 2*(8*T)) :
    oscillates F (2^n/8) (5^n*M) := by
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    rw [pow_succ] at hn ⊢
    have hx : (2:ℝ)^n / 8 ≤ T := by linarith only [hn]
    have hd := h.doubling hx (ih (by linarith only [hn,h.size]))
    have ho := le_mul_of_one_le_left (h.budget.trans hm) (one_le_pow₀
      (a:=(5:ℝ)) (n:=n) (by norm_num))
    intro x hxx
    exact (hd x (by linarith only [hxx])).trans (by
      rw [pow_succ (5:ℝ)]; linarith only [hm,ho])

theorem ThirdControl.net (h : ThirdControl T A F) (hc : Continuous F)
    {t : Finset Space} (ht : ProbeNet t) (hm : 0 ≤ M)
    (hh : ∀ y ∈ t, |F y-F 0| ≤ M) : oscillates F T (netFactor T * (M+A)) := by
  have hn : (2:ℝ)^(netOrder T) ≤ 8*T ∧ 8*T < 2^(netOrder T+1) := by
    rw [netOrder,dite_eq_left h.size]
    exact Classical.choose_spec (exists_nat_pow_near
      (show 1 ≤ 8*T by linarith only [h.size]) (by norm_num : (1:ℝ)<2))
  have hg := h.propagate (by linarith only [hm,h.budget]) (h.from_net hc ht hm hh)
    (netOrder T+1) (by rw [pow_succ]; linarith only [hn.1])
  intro x hx
  exact (hg x (by linarith only [hn.2,hx])).trans_eq (by unfold netFactor; ring)

end CoulombBEC
