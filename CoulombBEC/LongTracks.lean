module

public import CoulombBEC.TripMenu

/-!
# Exponential cost of long tracks in terms of a single end distribution
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {D n : ℕ} {m : ℕ+} {E s ρ B L : ℝ} {b : Box}

def farCount (ℓ : ℝ) (h : n+1 = 2^D) {N : ℕ} (g : Site → ℝ)
    (y : Fin (n+2) → Sites N m) :=
  ∑ i, farMark ℓ h g (oneTrack y i)

def FarBound (b : Box) (E s ρ : ℝ) (m : ℕ+) (h : n+1 = 2^D) (L : ℝ) :=
  ∀ (u : Sites b.N m → ℝ), GridEndpoint u → ∀ (g : Site → ℝ), TransportWeight b.side g →
    ∀ B, (∀ x, g x ≤ B) →
    (𝔼 y, ensemble b E s ρ u y * exp (farCount b.side h g y)) ≤
      exp 2 * 𝔼 x, u x ^ 2 * exp (farFactor B L * siteTally g (meshConfig x))

theorem OptionBound.far (hL : 3 ≤ L) (hs : 0 < s) {h : n+1 = 2^D}
    (hc : OptionBound b E s ρ m (menuTilt b.side h L) menuPrice) :
    FarBound b E s ρ m h L := by
  intro u hu g hg B hB
  refine le_trans ?_ ((hc (menuFactor B L g) u).trans ?_)
  · apply expect_le_expect
    intro y _
    refine mul_le_mul_of_nonneg_left ?_ (hu.positive hs E ρ y).le
    rw [farCount,exp_sum]
    exact prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le)
      (fun i _ ↦ menu_majorizes b.side_pos (by linarith) h hg hB (oneTrack y i))
  · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply expect_le_expect
    intro x _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [siteTally,mul_sum,exp_sum]
    exact prod_le_prod₀ (fun i _ ↦ sum_nonneg fun _ _ ↦ by positivity)
      (fun i _ ↦ menu_bound hL hg.1 B (meshSite (x i)))

theorem AdmitsTilts.long_tracks (ha : AdmitsTilts b E s) (hl : 1 < b.side/2)
    (h : n+1 = 2^D) (hL : 3 ≤ L) (ht : ((n:ℝ)+1)*s ≤ 1)
    (hp : ((n:ℝ)+1)*s*tripCost L ≤ 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ l : ℕ+ in atTop, FarBound b E s r l h L := by
  have hh (w : Option (TripWitness D)) :
      2*s*(∑ t, menuCharge h L w t) ≤ menuPrice w := by
    cases w with
    | none => simp [menuCharge,menuPrice]
    | some w =>
      exact tripCharge_bound h w.1 ha.1 (by push_cast; exact hp)
  filter_upwards [ha.options hl ht hh (menu_label b.side_pos h)] with r hr
  filter_upwards [hr] with l hh'
  exact hh'.far hL ha.1

end CoulombBEC
