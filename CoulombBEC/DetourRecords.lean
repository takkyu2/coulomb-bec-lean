module

public import CoulombBEC.DetourComparison

/-!
# An output is determined by a bounded height code on the affected columns alone
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Roof.Pair

variable {b : ℕ} {Ω Ξ ι : Type} {A : Pair b Ω} {B : Pair b Ξ}
    {a : Ω} {p q : Ξ} {U : Finset (Node b)} {W : ZMod b → Prop}
    {D : Bool → Field b}

theorem high_lip (A : Pair b Ω) (a : Ω) : Lipschitz (A.high a) := by
  intro i
  have h := ramp (A.capped a false) i
  have k := ramp (A.capped a true) i
  unfold high top
  omega

theorem sign_bound (h : ∀ x ∈ U, B.high q x.1 ≤ x.2) : B.sign U q ∈ marks U := by
  apply mem_product.mpr
  constructor <;> refine mem_pi.mpr fun x hx ↦ Fintype.mem_piFinset.mpr fun s ↦ mem_range.mpr ?_
  · exact Nat.lt_succ_of_le ((B.top_le q s x.1).trans (h x hx))
  exact digit_lt (ramp (B.capped q s)) x

structure Compatible (A : Pair b Ω) (a : Ω) (B : Pair b Ξ) (q : Ξ)
    (D : Bool → Field b) (W : ZMod b → Prop) : Prop where
  bound : ∀ s i, B.top q s i ≤ A.high a i
  agrees : ∀ i, 0 < A.high a i → ¬ W i → ∀ s k, k ≤ A.high a i →
    (B.alarm q s (i,k) ↔ D s (i,k))

theorem Compatible.sign (h : A.Compatible a B q D W) (hn : A.noted U a) :
    B.sign U q ∈ marks U := by
  apply sign_bound
  intro x hx
  exact (max_le (h.bound false x.1) (h.bound true x.1)).trans (hn x hx).1

theorem Compatible.le (h : A.Compatible a B p D W) (g : A.Compatible a B q D W)
    (hc : A.Covers a W U) (he : B.sign U p = B.sign U q) (s : Bool) (i : ZMod b) :
    B.top p s i ≤ B.top q s i := by
  refine level_le (B.capped p s) (ramp (B.capped q s)) (fun k hk ↦ ?_) _
  by_cases hp : 0 < A.high a k
  · by_cases hw : W k
    · exact (B.sign_eq he (A.covers_halo hc hw hp (near_self _ _)) s).le
    have hd := (h.agrees k hp hw s _ (g.bound s k)).mp hk
    exact False.elim (safe (B.capped q s) k ((g.agrees k hp hw s _ (g.bound s k)).mpr hd))
  exact (h.bound s k).trans (le_trans (not_lt.mp hp) (Nat.zero_le _))

theorem Compatible.unique (h : A.Compatible a B p D W) (g : A.Compatible a B q D W)
    (hc : A.Covers a W U) (he : B.sign U p = B.sign U q) :
    B.top p = B.top q :=
  funext fun s ↦ funext fun i ↦ le_antisymm (h.le g hc he s i) (g.le h hc he.symm s i)

theorem compatible_count {F : Finset ι} (hn : A.noted U a) (hc : A.Covers a W U)
    (hu : ∀ x ∈ U, 0 < x.2) (J : ι → (Bool → ZMod b → ℕ) → Prop)
    (hj : ∀ i ∈ F, ∃ q, A.Compatible a B q D W ∧ J i (B.top q))
    (hi : ∀ i ∈ F, ∀ k ∈ F, ∀ f, J i f → J k f → i = k) :
    (F.card : ℝ) ≤ exp (14*weight U) := by
  choose q hq hk using hj
  have he : F.card ≤ (marks U).card := by
    have hb : F.attach.card ≤ (marks U).card := by
      refine card_le_card_of_injOn (fun i : ↥F ↦ B.sign U (q i i.property)) ?_ ?_
      · intro i _
        exact (hq i i.property).sign hn
      intro i _ k _ h'
      have ht := (hq i i.property).unique (hq k k.property) hc h'
      exact Subtype.ext (hi i i.property k k.property _ (hk i i.property) (ht.symm ▸ hk k k.property))
    simpa using hb
  exact (Nat.cast_le.mpr he).trans (marks_size hu)

end Roof.Pair

end CoulombBEC
