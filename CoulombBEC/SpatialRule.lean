module

public import CoulombBEC.CenteredRows

/-!
# A finite rule for the unit orbitals, the long step and local ball masses
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}
variable {ℓ R s : ℝ} {w : Bool} {x y : Site}
attribute [local instance] site_neg_invariant

def sampleMass (ℓ : ℝ) (a : J → Site) (μ : J → ℝ) (R : ℝ) (x : Site) :=
  ∑ y, μ y * smearKernel ℓ R (x-a y)
def sampleRadii (s : ℝ) : Finset ℝ := {s/4,1,16,40}

structure SpatialRule (b : Box) (s : ℝ) (a : J → Site) (μ : J → ℝ) : Prop where
  short : 0 < s
  small : s < 1
  large : 40 < b.side/2
  pos : ∀ y, 0 < μ y
  total : ∑ y, μ y = b.volume
  norm : ∀ R ∈ sampleRadii s, ∀ x,
    1/2 ≤ sampleMass b.side a μ R x ∧ sampleMass b.side a μ R x ≤ 2
  unit : ∀ w x y, |sampleSum a μ (sampleDiff b.side 1 w x y)| ≤ 1/(2*b.volume)
  long : ∀ w x y, |sampleSum a μ (sampleDiff b.side 16 w x y)| ≤
    neutralMass 16/(8*b.volume)

theorem spatial_rule (hs : 0 < s) (ht : s < 1) (hl : 40 < b.side/2) :
    ∃ t : Finset Site, ∃ μ : t → ℝ, SpatialRule b s (fun y : t ↦ (y:Site)) μ := by
  have hv := b.vol_pos
  have h1 : 1 < b.side/2 := by linarith
  have h16 : 0 < (16:ℝ) := by norm_num
  have hn := neutralMass_pos h16
  have hr (R : ℝ) (hR : R ∈ sampleRadii s) : 0 < R ∧ R < b.side/2 := by
    simp only [sampleRadii,mem_insert,mem_singleton] at hR
    rcases hR with rfl|rfl|rfl|rfl <;> constructor <;> linarith
  have hW : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ R ∈ sampleRadii s,
      Accurate b δ (1/2) (sampleWeight b.side R) :=
    (eventually_all_finset _).mpr fun R hR ↦
      eventually_accurate (sampleWeight_cont (hr R hR).1 _) (by norm_num) b
  have hU : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ w,
      Accurate b δ (1/(2*b.volume)) (sampleDiff b.side 1 w) :=
    eventually_all.mpr fun w ↦
      eventually_accurate (sampleDiff_cont h1 zero_lt_one w) (by positivity) b
  have hL : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ w,
      Accurate b δ (neutralMass 16/(8*b.volume)) (sampleDiff b.side 16 w) :=
    eventually_all.mpr fun w ↦
      eventually_accurate (sampleDiff_cont h1 h16 w) (by positivity) b
  apply sample_exists (b:=b) (P:=fun z m ↦ SpatialRule b s z m)
  filter_upwards [hW,hU,hL] with δ hw hu hlong
  intro I _ z m h
  refine ⟨hs,ht,hl,h.pos,h.mass,?_,?_,?_⟩
  · intro R hR x
    have he := hw R hR h x 0
    rw [Box.volume,sampleWeight_int b.side_pos (hr R hR).1 (hr R hR).2,abs_le] at he
    change -_ ≤ sampleMass b.side z m R x - 1 ∧ sampleMass b.side z m R x - 1 ≤ _ at he
    constructor <;> linarith
  · intro w x y
    have he := hu w h x y
    rwa [Box.volume,sampleDiff_int h1 zero_lt_one h1,sub_zero] at he
  · intro w x y
    have he := hlong w h x y
    rwa [Box.volume,sampleDiff_int h1 h16 (by linarith),sub_zero] at he

end CoulombBEC
