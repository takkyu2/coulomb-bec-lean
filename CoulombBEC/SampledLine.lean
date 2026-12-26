module

public import CoulombBEC.ParallelSum

/-!
# Sparse samples, including the moved tagged endpoint, in tubes around a path
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Curve

variable {b : Box} {D : ℝ} {m : ℕ} {α : Type} {P Q : Curve b D m}
  {s t : Finset α} {x y : α → Site}

structure Samples (P : Curve b D m) (s : Finset α) (x : α → Site) where
  level : α → ℕ
  inj : Set.InjOn level ↑s
  bound : ∀ i ∈ s, level i ≤ m+1
  near : ∀ i ∈ s, spatial b (P.loc (level i)) (x i) ≤ D

def tubeFactor (D : ℝ) := (3+2*D) * (1+2*D)
def tubeSum (D : ℝ) := 4 * (2+2*D)^2

theorem tubeFactor_ge (hd : 1 ≤ D) : 1 ≤ tubeFactor D := by
  unfold tubeFactor
  nlinarith

theorem tubeSum_ge (hd : 1 ≤ D) : 1 ≤ tubeSum D := by
  unfold tubeSum
  nlinarith

namespace Samples

def shrink (A : P.Samples s x) (h : t ⊆ s) : P.Samples t x where
  level := A.level
  inj := A.inj.mono h
  bound i hi := A.bound i (h hi)
  near i hi := A.near i (h hi)

theorem ambient (A : P.Samples s x) (z : Site) :
    (∑ i ∈ s, decay 2 (spatial b (x i) z)) ≤ tubeSum D := by
  have hd := P.pace
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs,sum_empty]
    exact zero_le_one.trans (tubeSum_ge hd)
  obtain ⟨k,hk,he⟩ := exists_min_image s (fun i ↦ spatial b (x i) z) hs
  have h (i) (hi : i ∈ s) :
      1+((0:ℝ)+Nat.dist (A.level k) (A.level i)) ≤ (2+2*D)*(1+spatial b (x i) z) := by
    have hu := (P.lower _ _ (A.bound _ hk) (A.bound _ hi)).trans
      (spatial.shift b _ _ (x k) (x i))
    linarith only [hu,he i hi,A.near i hi,A.near k hk,spatial.tri b (x k) (x i) z,
      spatial.flip b z (x i),mul_nonneg (zero_le_one.trans hd) (spatial.nn b (x i) z)]
  refine (decay.row_scale (f:=fun i ↦ spatial b (x i) z) A.inj (p:=1) le_rfl le_rfl
    _ _ (by linarith) (fun _ _ ↦ spatial.nn ..) h).trans ?_
  norm_num [decay,tubeSum]
  linarith

theorem transverse (A : P.Samples s x) (B : Q.Samples t y) (h : P.Together Q)
    {i k : α} (hi : i ∈ s) (hk : k ∈ t) :
    1 + (P.sep Q (A.level i) + Nat.dist (A.level i) (B.level k)) ≤
      tubeFactor D * (1+spatial b (x i) (y k)) := by
  let v := spatial b (P.loc (A.level i)) (Q.loc (B.level k))
  have hw : v ≤ 2*D + spatial b (x i) (y k) := by
    unfold v
    linarith only [spatial.shift b (P.loc (A.level i)) (Q.loc (B.level k)) (x i) (y k),
      A.near i hi,B.near k hk]
  have hd := P.pace
  have hf : 1+v ≤ (1+2*D)*(1+spatial b (x i) (y k)) := by
    linarith only [hw,mul_nonneg (zero_le_one.trans hd) (spatial.nn b (x i) (y k))]
  rw [tubeFactor,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by linarith))
  unfold v
  linarith only [P.pace,sep_cross h (A.bound i hi) (B.bound k hk),
    h _ _ (A.bound i hi) (B.bound k hk),spatial.nn b (P.loc (A.level i)) (Q.loc (B.level k)),
    mul_nonneg (zero_le_one.trans hd) (spatial.nn b (P.loc (A.level i)) (Q.loc (B.level k)))]

end Samples

end Curve

end CoulombBEC
