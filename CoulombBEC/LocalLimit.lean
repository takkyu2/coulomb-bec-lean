module

public import CoulombBEC.LocalError

/-!
# High-density one-body correlations on every bounded range of displacements
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace CoulombBEC

variable {ι : Type*} {l : Filter ι} {B : ι → Box} {ψ : (i : ι) → Amp (B i).N}
    {r : ι → Site} {L : ℝ}

theorem coherence_limit_countable [l.IsCountablyGenerated] (h : ∀ i, Ground (B i) (ψ i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hL : 0 ≤ L) (hc : ∀ᶠ i in l, ChordBound (B i).side (r i) L) :
    Tendsto (fun i ↦ coherenceDifference (B i) (ψ i) (r i)) l (𝓝 0) := by
  have hz : ∀ᶠ i in l, ChordBound (B i).side 0 0 :=
    Eventually.of_forall fun _ ↦ zero_chord _
  have hu : Tendsto (fun M : ℝ ↦ L * (0 + 2/M * (972 * depletionConstant)) + |(0:ℝ)-0|)
      atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_id).mul_const
      (972 * depletionConstant)).const_mul L
  apply UpperAt.zero
  refine UpperAt.limit hu ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
  have hv := smoothed_characteristic (r := fun _ ↦ 0) h hl hd le_rfl hz hM.le
  have ha := integrate_heat_limit (r := fun _ ↦ 0) h hl hd le_rfl hz M
  have hb := integrate_heat_limit h hl hd hL hc M
  refine UpperAt.bound (((hv.add_const (2/M * (972 * depletionConstant))).const_mul L).add
    (ha.sub hb).abs) ?_
  filter_upwards [hc] with i hi
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ((h i).local_error hM hL hi))

theorem dense_limit {x : ι → ℝ} {G : ι → Prop}
    (hd : Tendsto (fun i ↦ (B i).density) l atTop) (hg : ∀ᶠ i in l, G i)
    (hx : ∀ u : ℕ → ι, (∀ n, G (u n)) →
      Tendsto (fun n ↦ (B (u n)).density) atTop atTop → Tendsto (fun n ↦ x (u n)) atTop (𝓝 0)) :
    Tendsto x l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hn
  have he (n : ℕ) : ∃ i, G i ∧ (n:ℝ) ≤ (B i).density ∧ ¬dist (x i) 0 < ε := by
    by_contra! hne
    apply hn
    filter_upwards [hg,hd.eventually (eventually_ge_atTop (n:ℝ))] with i hi hj
    exact hne i hi hj
  choose u hu using he
  have ht := hx u (fun n ↦ (hu n).1) (tendsto_atTop_mono (fun n ↦ (hu n).2.1)
    tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  exact (hu n).2.2 hn

theorem coherence_limit (h : ∀ i, Ground (B i) (ψ i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hL : 0 ≤ L) (hc : ∀ᶠ i in l, ChordBound (B i).side (r i) L) :
    Tendsto (fun i ↦ coherenceDifference (B i) (ψ i) (r i)) l (𝓝 0) := by
  refine dense_limit hd (hl.and hc) fun u hu hdu ↦ ?_
  exact coherence_limit_countable (B := fun n ↦ B (u n)) (ψ := fun n ↦ ψ (u n))
    (r := fun n ↦ r (u n)) (fun n ↦ h (u n)) (Eventually.of_forall fun n ↦ (hu n).1)
    hdu hL (Eventually.of_forall fun n ↦ (hu n).2)

end CoulombBEC
