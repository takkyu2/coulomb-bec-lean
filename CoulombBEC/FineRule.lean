module

public import CoulombBEC.AreaSurvey

/-!
# Uniform sampling of a small translated probability cloud
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}

def probeRadius : ℝ := 1/16

theorem probeRadius_pos : 0 < probeRadius := by norm_num [probeRadius]
theorem probeRadius_small : probeRadius < 1 := by norm_num [probeRadius]

structure FineRule (b : Box) (s : ℝ) (a : J → Site) (μ : J → ℝ) : Prop
    extends SpatialRule b s a μ where
  lower : ∀ x, 1/2 ≤ sampleMass b.side a μ probeRadius x
  probe : ∀ x y, |sampleSum a μ (sampleDiff b.side probeRadius false x y)| ≤ 1/(2*b.volume)

theorem fine_rule (hs : 0 < s) (ht : s < 1) (hl : 40 < b.side/2) :
    ∃ t : Finset Site, ∃ μ : t → ℝ, FineRule b s (fun y : t ↦ (y:Site)) μ := by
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
  have ha : 0 < probeRadius := probeRadius_pos
  have hA := eventually_accurate (sampleWeight_cont ha b.side) (by norm_num : (0:ℝ)<1/2) b
  have hB := eventually_accurate (sampleDiff_cont h1 ha false)
    (show 0 < 1/(2*b.volume) by positivity) b
  apply sample_exists (b:=b) (P:=fun z m ↦ FineRule b s z m)
  filter_upwards [hW,hU,hL,hA,hB] with δ hw hu hlong hnorm herr
  intro I _ z m h
  have hr' : probeRadius < b.side/2 := lt_trans probeRadius_small h1
  refine ⟨⟨hs,ht,hl,h.pos,h.mass,?_,?_,?_⟩,?_,?_⟩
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
  · intro x
    have he := hnorm h x 0
    rw [Box.volume,sampleWeight_int b.side_pos ha hr',abs_le] at he
    change -_ ≤ sampleMass b.side z m probeRadius x - 1 ∧ _ at he
    linarith only [he.1]
  intro x y
  have he := herr h x y
  rwa [Box.volume,sampleDiff_int h1 ha hr',sub_zero] at he

def fineMass (b : Box) (a : J → Site) (μ : J → ℝ) (x : Site) (y : J) :=
  μ y * smearKernel b.side probeRadius (x-a y) / sampleMass b.side a μ probeRadius x

def fineSignal (ℓ : ℝ) := siteConv (oneCloud ℓ) (cloudPDF ℓ probeRadius)

namespace FineRule
variable (m : FineRule b s a μ)
include m

theorem mpos (x : Site) : 0 < sampleMass b.side a μ probeRadius x :=
  lt_of_lt_of_le (by norm_num) (m.lower x)

theorem total_fine (x : Site) : ∑ y, fineMass b a μ x y = 1 := by
  simp only [fineMass,← sum_div]
  exact div_self (m.mpos x).ne'

theorem positive (x : Site) (y : J) : 0 ≤ fineMass b a μ x y :=
  div_nonneg (mul_nonneg (m.pos y).le (smear_bounds probeRadius_pos _ _).1) (m.mpos _).le

theorem upper_fine (x : Site) (y : J) :
    fineMass b a μ x y ≤ 2 * μ y * cloudHeight probeRadius := by
  have hp := m.pos y
  have hh := cloudHeight_pos probeRadius_pos
  rw [fineMass,div_le_iff₀ (m.mpos _)]
  linarith only [mul_le_mul_of_nonneg_left (smear_bounds probeRadius_pos b.side (x-a y)).2 hp.le,
    mul_le_mul_of_nonneg_left (m.lower x) (mul_pos hp hh).le]

theorem approximate (x t : Site) :
    |(∑ y, oneCloud b.side (t-a y) * fineMass b a μ x y) -
      fineSignal b.side (t-x)| ≤ 1/b.volume := by
  let S := ∑ y, oneCloud b.side (t-a y) * fineMass b a μ x y
  let H := fineSignal b.side (t-x)
  let M := sampleMass b.side a μ probeRadius x
  have hp : 0 < M := m.mpos x
  have he : (S-H)*M = sampleSum a μ (sampleDiff b.side probeRadius false x t) := by
    rw [sub_mul,show H*M = ∑ y, H*(μ y * smearKernel b.side probeRadius (x-a y)) by
      rw [← mul_sum]; rfl]
    unfold S
    rw [sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [fineMass,mul_assoc,div_mul_cancel₀ _ hp.ne']
    change _ = μ y * (_ * (oneCloud b.side (t-a y) - H))
    ring
  change |S-H| ≤ _
  rw [← mul_le_mul_iff_left₀ hp,show |S-H| * M = |(S-H)*M| by rw [abs_mul,abs_of_pos hp],he]
  refine (m.probe x t).trans ?_
  have hv := b.vol_pos
  field_simp
  linarith only [show 1/2 ≤ M from m.lower x]

end FineRule

end CoulombBEC
