module

public import CoulombBEC.InverseRows

/-!
# Separation and speed of a displaced path in physical distance
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

def spatial (b : Box) (x y : Site) := siteRadius b.side (x-y)

namespace spatial

variable {b : Box} {x y z : Site}

theorem nn (b : Box) (x y : Site) : 0 ≤ spatial b x y := radius_nn b.side_pos _
theorem self (b : Box) (x : Site) : spatial b x x = 0 := by rw [spatial,sub_self,siteRadius_zero]
theorem flip (b : Box) (x y : Site) : spatial b x y = spatial b y x := radius_flip ..
theorem tri (b : Box) (x y z : Site) :
    spatial b x y ≤ spatial b x z + spatial b z y := radius_chain b.side_pos x y z

theorem shift (b : Box) (x y u v : Site) :
    spatial b x y ≤ spatial b x u + spatial b u v + spatial b y v := by
  linarith only [tri b x y u,tri b u y v,flip b y v]

end spatial

structure Curve (b : Box) (D : ℝ) (m : ℕ) where
  loc : ℕ → Site
  pace : 1 ≤ D
  lower : ∀ i k, i ≤ m+1 → k ≤ m+1 → (Nat.dist i k:ℝ) ≤ spatial b (loc i) (loc k)
  step : ∀ i, i ≤ m → spatial b (loc i) (loc (i+1)) ≤ D

namespace Curve

variable {b : Box} {D : ℝ} {m : ℕ} (P : Curve b D m)

theorem segment {i k : ℕ} (hi : i ≤ k) (hk : k ≤ m+1) :
    spatial b (P.loc i) (P.loc k) ≤ D * (↑(k-i):ℝ) := by
  induction k, hi using Nat.le_induction with
  | base => simp [spatial.self]
  | succ k hi ih =>
    have h := P.step k (by omega)
    rw [Nat.succ_sub hi,Nat.cast_succ,mul_add,mul_one]
    exact (spatial.tri b _ _ (P.loc k)).trans (add_le_add (ih (by omega)) h)

theorem upper {i k : ℕ} (hi : i ≤ m+1) (hk : k ≤ m+1) :
    spatial b (P.loc i) (P.loc k) ≤ D * (Nat.dist i k:ℝ) := by
  rcases le_total i k with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    exact P.segment h hk
  rw [spatial.flip,Nat.dist_eq_sub_of_le_right h]
  exact P.segment h hi

def Together (Q : Curve b D m) := ∀ i k, i ≤ m+1 → k ≤ m+1 →
  (Nat.dist i k:ℝ) ≤ spatial b (P.loc i) (Q.loc k)

theorem Together.rev {P Q : Curve b D m} (h : P.Together Q) : Q.Together P := by
  intro k i hk hi
  rw [spatial.flip,Nat.dist_comm]
  exact h i k hi hk

theorem offdiag (Q : Curve b D m) {i k : ℕ} (hi : i ≤ m+1) (hk : k ≤ m+1) :
    spatial b (P.loc i) (Q.loc i) ≤ spatial b (P.loc i) (Q.loc k) +
      D * (Nat.dist i k:ℝ) := by
  have hh := spatial.tri b (P.loc i) (Q.loc i) (Q.loc k)
  rw [spatial.flip b (Q.loc k) (Q.loc i)] at hh
  exact hh.trans (add_le_add le_rfl (Q.upper hi hk))

end Curve

end CoulombBEC
