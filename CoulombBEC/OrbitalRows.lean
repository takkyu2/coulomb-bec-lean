module

public import CoulombBEC.TrialBump
public import CoulombBEC.DoubleLoss

/-!
# Exact reduction of one and two orbital insertions to continuous spatial rows
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

attribute [local instance] site_neg_invariant
variable {b : Box} {ℓ R : ℝ} {U V : Site → ℝ}
variable {J : Type} {N : ℕ} {a : J → Site} {i j : Fin N} {X : Torus N}

def orbitals (ℓ : ℝ) (a : J → Site) := fun y ↦ testOrb ℓ (a y)
def landed (a : J → Site) (x : Site) (v : Decision J) : Site :=
  v.elim x (Sum.elim a a)

theorem trialList (hs : 2 < ℓ/2) (a : J → Site) (y : J) :
    SiteTrial ℓ trialBudget (orbitals ℓ a y) := testOrb_trial hs _

theorem twins_sq (hl : 0 < ℓ) (a : J → Site) (w : J ⊕ J) (r : Site) :
    ‖twins (orbitals ℓ a) w r‖^2 = cloudPDF ℓ 1 (r - Sum.elim a a w) := by
  cases w <;> exact testOrb_sq hl _ _

theorem sample_translate (U V : Site → ℝ) (x z : Site) :
    (∫ s, U (x-s) * V (s-z)) = siteConv U V (x-z) := by
  unfold siteConv
  rw [← integral_sub_left_eq_self (fun y ↦ U y * V (x-z-y)) volume x]
  have he (s : Site) : x-z-(x-s) = s-z := by abel
  simp only [he]

theorem read_orbit (hl : 0 < ℓ) (a : J → Site) (x y : Site) (v : Decision J)
    (u : J ⊕ J) : readPair (twins (orbitals ℓ a)) (greenKernel ℓ 1) x y v (some u) =
    rowCloud ℓ v.isSome (landed a x v - Sum.elim a a u) := by
  cases v
  · simp only [readPair,readSite,twins_sq hl,sample_translate]
    rfl
  next w =>
    simp only [readPair,readSite,twins_sq hl,sample_translate]
    have he (s : Site) : oneCloud ℓ (s-Sum.elim a a u) = oneCloud ℓ (Sum.elim a a u-s) := by
      change rowCloud ℓ false _ = rowCloud ℓ false _
      rw [← rowCloud_even hl false (s-_),neg_sub]
    change (∫ s, oneCloud ℓ (s-Sum.elim a a u) * cloudPDF ℓ 1 (s-Sum.elim a a w)) =
      rowCloud ℓ true (Sum.elim a a w - Sum.elim a a u)
    simp only [he,sample_translate]
    change rowCloud ℓ true _ = _
    rw [← rowCloud_even hl true (Sum.elim a a u - _),neg_sub]

theorem orbital_row (hl : 0 < ℓ) (a : J → Site) (X : Torus N)
    (i : Fin N) (v : Decision J) :
    cloudRow (orbitals ℓ a) (greenKernel ℓ 1) X i v =
      fun y ↦ rowCloud ℓ v.isSome (landed a (site X i) v - a y) := by
  funext y
  exact read_orbit hl a _ _ v (.inl y)

theorem orbital_read (hl : 0 < ℓ) (a : J → Site) (X : Torus N) (i j : Fin N)
    (v : Decision J) (y : J) :
    cloudPair (orbitals ℓ a) (greenKernel ℓ 1) X i j v (some (.inl y)) =
      rowCloud ℓ v.isSome (landed a (site X i) v - a y) :=
  read_orbit hl a _ _ v (.inl y)

theorem orbital_left (hs : 2 < ℓ/2) (a : J → Site) (X : Torus N) (i j : Fin N)
    (w : J ⊕ J) :
    cloudPair (orbitals ℓ a) (greenKernel ℓ 1) X i j (some w) none =
      oneCloud ℓ (landed a (site X i) (some w) - site X j) := by
  have hl : 0 < ℓ := by linarith
  rw [cloudPair_symm (trialList hs a) (greenKernel_int hl (by linarith))
    (greenKernel_even hl zero_lt_one),cloudPair,read_orbit hl]
  change rowCloud ℓ false (site X j - Sum.elim a a w) =
    rowCloud ℓ false (Sum.elim a a w - site X j)
  rw [← rowCloud_even hl false (site X j - _),neg_sub]

end CoulombBEC
