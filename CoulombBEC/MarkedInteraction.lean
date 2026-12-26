module

public import CoulombBEC.CenterInteraction

/-!
# Large displacements of one or two reference charges
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T : ℝ}
variable (j : PathGrid b τ)

def jumpPrice (T : ℝ) (o p v : j.Vertex) :=
  flag (p ≠ v) * (diffPrice T * rayWeight b.side (j.gap o p) +
    diffPrice T * rayWeight b.side (j.gap o v))

def doublePrice (o p u v : j.Vertex) :=
  flag (o ≠ u ∧ p ≠ v) * (sourcePrice * monoWeight b.side (j.gap o p) +
    sourcePrice * monoWeight b.side (j.gap o v) +
    sourcePrice * monoWeight b.side (j.gap p u) +
    sourcePrice * monoWeight b.side (j.gap u v))

def edgePrice (T : ℝ) (o p u v : j.Vertex) :=
  pairPrice T * neutralWeight b.side (j.gap o p) +
  j.jumpPrice T o p v + j.jumpPrice T p o u + j.doublePrice o p u v

theorem double_jump (hl : 1 < b.side/2) (o p u v : j.Vertex) :
    |j.center (o-p) - j.center (o-v) - j.center (p-u) + j.center (u-v)| ≤
      j.doublePrice o p u v := by
  unfold doublePrice
  by_cases h : o ≠ u ∧ p ≠ v
  · rw [flag_yes h,one_mul]
    exact (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add
      ((abs_sub ..).trans (add_le_add (j.center_atom hl _ _) (j.center_atom hl _ _)))
      (j.center_atom hl _ _))) (j.center_atom hl _ _))
  rw [flag_no h,zero_mul]
  by_cases h₀ : o=u
  · subst u
    rw [j.center_symm p o]
    simp only [show ∀ x y : ℝ, x-y-x+y=0 by intros; ring,abs_zero,le_refl]
  have hp : p=v := by by_contra a; exact h ⟨h₀,a⟩
  subst v
  rw [j.center_symm p u]
  simp

variable {j} {a c o p : j.Vertex}

theorem within.jump (ha : j.within T a o) (hl : 1 < b.side/2) (ht : 1 ≤ T)
    (p v : j.Vertex) :
    |(j.center (a-p) - j.center (o-p)) - (j.center (a-v) - j.center (o-v))| ≤
      j.jumpPrice T o p v := by
  by_cases hp : p=v
  · subst v
    simp [jumpPrice]
  rw [jumpPrice,flag_yes hp,one_mul]
  exact (abs_sub ..).trans (add_le_add (ha.step hl ht _) (ha.step hl ht _))

theorem within.marked (ha : j.within T a o) (hc : j.within T c p)
    (hl : 1 < b.side/2) (ht : 1 ≤ T) (u v : j.Vertex) :
    |j.center (a-c) - j.center (a-v) - j.center (c-u) + j.center (u-v)| ≤
      j.edgePrice T o p u v := by
  have he := add_le_add (add_le_add (add_le_add (ha.mixed hc hl ht)
    (ha.jump hl ht p v)) (hc.jump hl ht o u)) (j.double_jump hl o p u v)
  refine le_trans ?_ he
  rw [j.center_symm p o]
  have hx (x s t u v : ℝ) (he : x = s+t+u+v) : |x| ≤ |s| + |t| + |u| + |v| := by
    rw [he]
    exact (abs_add_le ..).trans
      (add_le_add ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)) le_rfl)
  apply hx
  ring

end PathGrid

end CoulombBEC
