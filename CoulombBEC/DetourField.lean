module

public import CoulombBEC.CellEligibility

/-!
# Upper obstacles on two finite lists of columns, measured on the physical reverse path
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Roof

structure Screen (n : ℕ) where
  width : ℕ
  height : ℕ
  center : Bool → Node n → Site

namespace Screen

variable {b : Box} {τ e : ℝ} {n : ℕ} {j : PathGrid b τ} {f : Amp b.N} {F : FieldFn b.N}

def active (C : Screen n) (x : Node n) := x.1.val < C.width ∧ x.2 < C.height

def zone [NeZero n] (C : Screen n) :=
  ((univ : Finset Bool) ×ˢ ((univ : Finset (ZMod n)) ×ˢ range C.height)).filter
    (fun x ↦ x.2.1.val < C.width)

theorem mem_zone [NeZero n] {C : Screen n} {x : Point n} : x ∈ C.zone ↔ C.active x.2 := by
  simp only [zone,active,mem_filter,mem_product,mem_range,mem_univ,true_and,and_comm]

def real (C : Screen n) (g : Gate) (j : PathGrid b τ) : Pair n j.Path where
  t := C.height
  alarm a s p := C.active p ∧ g.blocked j (C.center s p) a
  capped _ _ _ _ h := h.1.2

def test (C : Screen n) (g : Gate) (j : PathGrid b τ) (Y : j.Point) :
    Pair n (Bool → j.Tracks) where
  t := C.height
  alarm a s p := C.active p ∧ ¬g.OpenCell j Y (C.center s p) (a s)
  capped _ _ _ _ h := h.1.2

def location (C : Screen n) (S : Finset (Point n)) (p : ↥S) := C.center p.val.1 p.val.2

variable [NeZero n] {g : Gate} {C : Screen n}

structure Sparse (C : Screen n) (b : Box) (g : Gate) : Prop where
  separated : ∀ S ⊆ C.zone, (S : Set (Point n)).Pairwise Apart →
    WideSites b.side g.R (C.location S)
  area : ∀ S ⊆ C.zone, (S : Set (Point n)).Pairwise Apart →
    AreaCount b.side g.L (C.location S)

theorem Sparse.family (h : C.Sparse b g) (hg : Ground b f) (hf : RealWave F f)
    (hl : 3*g.radius < b.side/2) (hd : g.density ≤ b.density)
    (hτ : 0 < τ) (ht : τ ≤ g.horizon)
    {S : Finset (Point n)} (hs : S ⊆ C.zone) (hn : S.Nonempty)
    (hp : (S : Set (Point n)).Pairwise Apart) :
    ∀ᶠ j in refinements b τ (form b.side f) F, j.chance (form b.side f)
      (fun a ↦ ∀ p ∈ S, (C.real g j).alarm a p.1 p.2) ≤ exp (-(g.rate*b.density*S.card)) := by
  have : Nonempty (↥S) := hn.to_subtype
  filter_upwards [g.simultaneous hg hf hl hd (h.separated S hs hp) (h.area S hs hp) hτ ht,
    grid_ready b τ (form b.side f) F] with j h₁ h₂
  rw [Fintype.card_coe] at h₁
  exact (h₂.1.1.subset hτ (fun _ ha p ↦ (ha _ p.property).2)).trans h₁

theorem Sparse.rare (h : C.Sparse b g) (hg : Ground b f) (hf : RealWave F f)
    (hl : 3*g.radius < b.side/2) (hd : g.density ≤ b.density)
    (hτ : 0 < τ) (ht : τ ≤ g.horizon) :
    ∀ᶠ j in refinements b τ (form b.side f) F,
      (C.real g j).Rare (form b.side f) (g.rate*b.density) := by
  have ha : ∀ᶠ j in refinements b τ (form b.side f) F, ∀ S ∈ C.zone.powerset,
      S.Nonempty → (S : Set (Point n)).Pairwise Apart → j.chance (form b.side f)
        (fun a ↦ ∀ p ∈ S, (C.real g j).alarm a p.1 p.2) ≤ exp (-(g.rate*b.density*S.card)) :=
    (eventually_all_finset _).mpr fun _ hs ↦ eventually_all.mpr fun hn ↦
      eventually_all.mpr fun hp ↦ h.family hg hf hl hd hτ ht (mem_powerset.mp hs) hn hp
  filter_upwards [ha] with j hj S hn hp
  by_cases hs : S ⊆ C.zone
  · exact hj S (mem_powerset.mpr hs) hn hp
  have he (a : j.Path) : ¬ ∀ p ∈ S, (C.real g j).alarm a p.1 p.2 :=
    fun hh ↦ hs (fun p h ↦ mem_zone.mpr (hh p h).1)
  simp only [PathGrid.chance,PathGrid.average,flag_no (he _),mul_zero]
  simpa using (exp_pos (-(g.rate*b.density*S.card))).le

end Screen
end Roof

end CoulombBEC
