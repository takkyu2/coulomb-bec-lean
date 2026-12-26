module

public import CoulombBEC.CandidateCounts

/-!
# A common terminal test with slack for two moved labels and two changed short indicators
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Gate

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {X Y : j.Point} {x y : j.Tracks}
    {I S : Finset (Fin b.N)} {z : Site} {g : Gate}

def capacity (g : Gate) := g.level / halfTail 3 g.radius + 2
def limit (g : Gate) := movementPrice 0 g.level
def minimum (g : Gate) (b : Box) := g.count / 2 * b.density
def inverse (g : Gate) (b : Box) := (g.minimum b)⁻¹
def selectionCap (g : Gate) := max 1 (g.capacity / (g.count/2))

theorem capacity_pos (g : Gate) : 0 < g.capacity :=
  add_pos (div_pos g.level_pos (halfTail_pos _ g.radius_pos.le)) zero_lt_two

theorem minimum_pos (g : Gate) (b : Box) : 0 < g.minimum b :=
  mul_pos (half_pos g.count_pos) b.density_pos

theorem inverse_pos (g : Gate) (b : Box) : 0 < g.inverse b := inv_pos.mpr (g.minimum_pos b)

theorem selectionCap_ge (g : Gate) : 1 ≤ g.selectionCap := le_max_left _ _

structure Scale (g : Gate) (b : Box) : Prop where
  side : 1 < b.side/2
  density : 1 ≤ b.density
  margin : g.a ≤ g.count/4
  count : 16 ≤ g.count*b.density

structure Eligible (g : Gate) (j : PathGrid b τ) (Y : j.Point) (z : Site) : Prop where
  cap : ((j.binAt Y g.radius z).card:ℝ) ≤ g.capacity * b.density
  probes : ∀ v ∈ g.t, |fieldIncrement b z v (meshConfig Y)| ≤ g.limit

structure OpenCell (g : Gate) (j : PathGrid b τ) (Y : j.Point) (z : Site) (y : j.Tracks) : Prop
    extends g.Eligible j Y z where
  enough : g.minimum b ≤ j.supply (j.binAt Y g.radius z) y

theorem Eligible.ticket (h : g.Eligible j Y z) :
    (j.binAt Y g.radius z).card * g.inverse b ≤ g.selectionCap := by
  refine le_trans (mul_le_mul_of_nonneg_right h.cap (g.inverse_pos b).le) ?_
  rw [inverse,minimum,← div_eq_mul_inv,mul_div_mul_right _ _ b.density_pos.ne']
  exact le_max_right _ _

theorem OpenCell.funded (h : g.OpenCell j Y z y) :
    1 ≤ g.inverse b * j.supply (j.binAt Y g.radius z) y := by
  rw [inverse,← div_eq_inv_mul,one_le_div (g.minimum_pos b)]
  exact h.enough

theorem Scale.open_of_free (h : g.Scale b)
    (hc : I.card ≤ 2) (hx : j.Frozen I X Y) (hs : S.card ≤ 2)
    (he : ∀ i ∈ j.binAt Y g.radius z, i ∉ S → y i = x i)
    (hf : ¬g.blocked j z (bringHome X x)) : g.OpenCell j Y z y := by
  rw [blocked,not_or,PathGrid.unready,not_not,PathGrid.excess,not_le] at hf
  obtain ⟨hu,hl⟩ := hf
  simp only [PathGrid.finish,home_last] at hu
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hb := (PathGrid.bin_density (j:=j) g.radius_pos.le X z).trans
      (mul_le_mul_of_nonneg_right hu.2.1 b.density_pos.le)
    rw [mul_comm,← le_div_iff₀ (halfTail_pos 3 g.radius_pos.le),
      mul_div_right_comm] at hb
    have hy : j.Frozen I Y X := fun i hi ↦ (hx i hi).symm
    rw [capacity,add_mul]
    exact (hy.capacity hc _ _).trans (add_le_add hb (le_mul_of_one_le_right zero_le_two h.density))
  · apply moved_probes h.side h.density g.level_pos.le hc _ z hu.2.2
    intro i hi
    change meshSite (Y i) = meshSite (X i)
    rw [hx i hi]
  have huv := hu.1
  rw [← j.bin_hits] at huv
  have hb := j.bin_exact X g.radius z x
  have hk := hx.shortage hc g.radius z x
  have hg := PathGrid.supply_shift hs he
  unfold minimum
  linarith only [huv,hl,hb,hk,hg,h.count,mul_le_mul_of_nonneg_right h.margin b.density_pos.le]

end Gate

end CoulombBEC
