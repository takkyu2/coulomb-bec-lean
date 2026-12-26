module

public import CoulombBEC.TailLimit
public import CoulombBEC.TailForceError
public import CoulombBEC.FilteredStress

/-!
# Passage to the full spectral coefficients without a uniform gap assumption
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ z : Amp b.N} {S : Set (Amp b.N)} {R : ℝ} {p : Wave}

theorem spectral_closed {ι : Type*} {F : ℝ → ι → ℝ} {f : ι → ℝ} {A : ℝ}
    (hf : ∀ i, 0 ≤ f i) (ht : ∀ i, Tendsto (fun P ↦ F P i) atTop (𝓝 (f i)))
    (hb : ∀ᶠ P in atTop, ∀ s : Finset ι, ∑ i ∈ s, F P i ≤ A) :
    Summable f ∧ ∑' i, f i ≤ A := by
  have hu (s : Finset ι) : ∑ i ∈ s, f i ≤ A :=
    le_of_tendsto (tendsto_finsetSum _ (fun i _ ↦ ht i)) (hb.mono fun _ h ↦ h s)
  exact ⟨summable_of_sum_le hf hu,Real.tsum_le_of_sum_le hf hu⟩

theorem tailResolved_spectral (h : Ground b ψ) (hs : Family b S) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hp : p ≠ 0) (hr : 0 < R) :
    Summable (fun i : S ↦ tailResolved b R p ψ i.val ^ 2 / gap b ψ i.val) ∧
      ∑' i : S, tailResolved b R p ψ i.val ^ 2 / gap b ψ i.val ≤ tailBudget b R p ψ := by
  refine spectral_closed (ι := S) (f := fun i ↦ tailResolved b R p ψ i.val ^ 2 / gap b ψ i.val)
    (F := fun P i ↦ finiteResolved b R P p ψ i.val ^ 2 / gap b ψ i.val)
    (fun i ↦ div_nonneg (sq_nonneg _) (h.gap_nonneg hs i))
    (fun i ↦ ((finiteResolved_limit h.eigen.regular (hs.eigen i).regular hr p).pow 2).div_const (gap b ψ i.val))
    (Eventually.of_forall fun P s ↦ ?_)
  obtain ⟨hi,he⟩ := finiteResolved_spectral h hs hl hd hp hr P
  exact (hi.sum_le_tsum s (fun i _ ↦ div_nonneg (sq_nonneg _) (h.gap_nonneg hs i))).trans he

theorem finiteDiff_limit (hf : Regular b.side ψ) (hz : Domain b.side z)
    (hr : 0 < R) (p : Wave) :
    Tendsto (fun P ↦ dot z (finiteDiff b R P p ψ)) atTop (𝓝 (tailDifference b R p ψ z)) := by
  refine ((finiteForce_limit hf hz hr p).sub_const _).congr' (Eventually.of_forall fun P ↦ ?_)
  exact (dot_sub hz ((hf.domain.probe _ _ _).scalar _) (hf.domain.density p)).symm

theorem tailDifference_spectral (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hp : p ≠ 0) (hr : 0 < R) :
    Summable (fun i : S ↦ gap b ψ i.val * tailDifference b R p ψ i.val ^ 2) ∧
      ∑' i : S, gap b ψ i.val * tailDifference b R p ψ i.val ^ 2 ≤ tailError b R p := by
  refine spectral_closed (ι := S) (f := fun i ↦ gap b ψ i.val * tailDifference b R p ψ i.val ^ 2)
    (F := fun P i ↦ gap b ψ i.val * dot i.val (finiteDiff b R P p ψ)^2)
    (fun i ↦ mul_nonneg (h.gap_nonneg hc.1 i) (sq_nonneg _))
    (fun i ↦ ((finiteDiff_limit h.eigen.regular (hc.1.eigen i).1 hr p).pow 2).const_mul (gap b ψ i.val)) ?_
  filter_upwards [eventually_ge_atTop (radius b.side p)] with P hP
  intro s
  obtain ⟨hf,hb⟩ := h.finiteDiff_reg R P p
  have ht := hc.energy_parseval h hf hb
  have hu : energy b.side p ≤ P^2 := pow_le_pow_left₀ (norm_nonneg _) hP _
  exact (ht.summable.sum_le_tsum s (fun i _ ↦
    mul_nonneg (h.gap_nonneg hc.1 i) (sq_nonneg _))).trans
      (ht.tsum_eq.trans_le (h.finiteDiff_estimate hl hd hp hr hu))

end CoulombBEC
