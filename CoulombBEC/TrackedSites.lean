module

public import CoulombBEC.Trajectory
public import CoulombBEC.PathMeasure

/-!
# Confined paths are stable when replacing all positions by their lattice representatives
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {τ : ℝ} {m : ℕ+} {R : ℝ}

theorem meshRadius_small (ℓ : ℝ) (hl : 0 < ℓ) :
    ∀ᶠ m : ℕ+ in atTop, ℓ / m.val ≤ 1/16 := by
  filter_upwards [partition_fine (show 0 < 1/(32*ℓ) by positivity)] with m hm
  have hp : 0 < (m.val:ℝ) := by exact_mod_cast m.pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hm
  rw [div_le_iff₀ hp]
  linarith only [hm]

theorem rounded_pair_radius {ℓ : ℝ} (hl : 0 < ℓ) (hm : ℓ / m.val ≤ 1/16) (x y : Site) :
    siteRadius ℓ (x-y) ≤ siteRadius ℓ (meshSite (meshIndex m.val x) -
      meshSite (meshIndex m.val y)) + 1/8 := by
  let a := meshSite (meshIndex m.val x)
  let c := meshSite (meshIndex m.val y)
  have hh := siteRadius_sub hl x y a
  have hv := siteRadius_sub hl y a c
  have hx := (meshIndex_radius m.val hl x).trans hm
  have hy := (meshIndex_radius m.val hl y).trans hm
  change siteRadius ℓ (x-a) ≤ 1/16 at hx
  change siteRadius ℓ (y-c) ≤ 1/16 at hy
  change _ ≤ siteRadius ℓ (a-c) + 1/8
  linarith only [hh,hv,hx,hy]

def withinTrip (b : Box) {n : ℕ} (R : ℝ) (z : Site) (X : History b.N n) (i : Fin b.N) :=
  siteRadius b.side (site (X (Fin.last (n+1))) i - z) ≤ R ∧
  ∀ k, siteRadius b.side (site (X k) i - site (X (Fin.last (n+1))) i) ≤ 1/4

theorem confined_eq {n : ℕ} (b : Box) (R : ℝ) (z : Site) (X : History b.N n) :
    confinedCount b R z X = ∑ i, flag (withinTrip b R z X i) := by
  apply sum_congr rfl
  intro i _
  split
  · exact (flag_yes (P:=withinTrip b R z X i) (by assumption)).symm
  · exact (flag_no (P:=withinTrip b R z X i) (by assumption)).symm

theorem PathGrid.hits_le (j : PathGrid b τ) (hm : b.side / j.m.val ≤ 1/16)
    (z : Site) (X : History b.N j.n) :
    localHits b R z (meshConfig (j.finish (roundPath j.m X))) ≤
      j.longHits R z (roundPath j.m X) + confinedCount b (R+1) z X := by
  rw [localHits,longHits,confined_eq,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let x := site (X (Fin.last (j.n+1))) i
  let a := meshSite (meshIndex j.m.val x)
  change reached b.side R (a-z) ≤ flag (¬j.short (roundPath j.m X) i) * reached b.side R (a-z) +
    flag (withinTrip b (R+1) z X i)
  by_cases hi : j.short (roundPath j.m X) i
  · rw [flag_no (not_not.mpr hi), zero_mul,zero_add]
    unfold reached
    split
    next hv =>
      refine le_of_eq (flag_yes ?_).symm
      refine ⟨?_,fun k ↦ ?_⟩
      · have hx : siteRadius b.side (x-a) ≤ 1/16 :=
          (meshIndex_radius _ b.side_pos x).trans hm
        have hz := siteRadius_sub b.side_pos x z a
        rw [← siteRadius_neg b.side (z-a),neg_sub] at hz
        change siteRadius b.side (x-z) ≤ R+1
        linarith only [hv,hx,hz]
      · refine (rounded_pair_radius b.side_pos hm (site (X k) i) x).trans ?_
        exact (add_le_add (ShortTrip.stays hi b.side_pos k) le_rfl).trans_eq (by norm_num)
    · exact flag_nn _
  · rw [flag_yes hi,one_mul]
    exact le_add_of_nonneg_right (flag_nn _)

theorem Gate.few_blocked (g : Gate) (ha : g.a = 1/2*g.count) (j : PathGrid b τ)
    (hm : b.side / j.m.val ≤ 1/16) (z : Site) (X : History b.N j.n)
    (hf : confinedCount b (g.radius+1) z X ≤ g.count/2*b.density) :
    g.blocked j z (roundPath j.m X) := by
  by_cases hr : j.unready g.radius g.count g.level g.t z (roundPath j.m X)
  · exact Or.inl hr
  right
  unfold PathGrid.unready at hr
  have hh := (not_not.mp hr).1.trans (j.hits_le hm z X)
  unfold PathGrid.excess
  rw [ha]
  linarith only [hf,hh]

end CoulombBEC
