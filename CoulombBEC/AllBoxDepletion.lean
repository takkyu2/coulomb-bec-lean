module

public import CoulombBEC.UniformWindow

/-!
# High-density Bose condensation and sharp depletion without a volume restriction
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

theorem all_box_errors {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} (h : ∀ i, ComplexGround (B i) (f i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop) :
    Tendsto (fun i ↦ (B i).density * (1 - complexQ (f i)) - boxSum (B i).side) l (𝓝 0) ∧
    Tendsto (fun i ↦ occupationDistance (B i) (f i)) l (𝓝 0) :=
  window_depletion_limit h hl hd (Fluct.uniform_window hl hd)

theorem depletion_coefficient {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} (h : ∀ i, ComplexGround (B i) (f i))
    (hl : Tendsto (fun i ↦ (B i).side) l atTop) (hd : Tendsto (fun i ↦ (B i).density) l atTop) :
    Tendsto (fun i ↦ (B i).density * (1 - complexQ (f i))) l (𝓝 depletionConstant) := by
  have ht := (all_box_errors h (hl.eventually (eventually_ge_atTop 1)) hd).1
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using ht.add (boxSum_limit.comp hl)

theorem uniform_depletion {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (b : Box) (f : State b.N), 1 ≤ b.side → D ≤ b.density →
      ComplexGround b f → |b.density * (1 - complexQ f) - boxSum b.side| < ε ∧
        occupationDistance b f < ε := by
  by_contra! hn
  choose B f hl hd hg hu using fun d : ℝ ↦ hn (max 1 d) (le_max_left ..)
  have ht : Tendsto (fun d ↦ (B d).density) atTop atTop :=
    tendsto_atTop_mono (fun d ↦ (le_max_right 1 d).trans (hd d)) tendsto_id
  have hh := all_box_errors hg (Eventually.of_forall hl) ht
  obtain ⟨d,h1,h2⟩ := ((hh.1.abs.eventually (gt_mem_nhds (by rwa [abs_zero] : |(0:ℝ)| < ε))).and
    (hh.2.eventually (gt_mem_nhds he))).exists
  exact (not_le.mpr h2) (hu d h1)

theorem uniform_bec :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (b : Box) (f : State b.N), 1 ≤ b.side → D ≤ b.density →
      ComplexGround b f → 0 ≤ 1 - complexQ f ∧
        1 - complexQ f ≤ (972 * depletionConstant + 1) / b.density := by
  obtain ⟨D,hD,h⟩ := uniform_depletion zero_lt_one
  refine ⟨D,hD,fun b f hl hd hg ↦ ⟨sub_nonneg.mpr (complexQ_bounds hg).2,?_⟩⟩
  rw [le_div_iff₀ b.density_pos]
  linarith only [(abs_lt.mp (h b f hl hd hg).1).2,(boxSum_bound b.side_pos).2]

theorem high_density_bec {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} (h : ∀ i, ComplexGround (B i) (f i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop) :
    Tendsto (fun i ↦ complexQ (f i)) l (𝓝 1) := by
  obtain ⟨D,_,hu⟩ := uniform_bec
  have ht : Tendsto (fun i ↦ 1 - complexQ (f i)) l (𝓝 0) := by
    have hh := hd.const_div_atTop (972 * depletionConstant + 1)
    have ha := (hl.and (hd.eventually (eventually_ge_atTop D))).mono
      (fun i hi ↦ hu _ _ hi.1 hi.2 (h i))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (ha.mono fun _ hi ↦ hi.1) (ha.mono fun _ hi ↦ hi.2)
  simpa only [sub_sub_cancel,sub_zero] using ht.const_sub 1

end CoulombBEC
