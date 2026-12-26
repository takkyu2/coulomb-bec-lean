module

public import CoulombBEC.PairPayment

/-!
# The retained two interacting families and the remaining charges
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ}
    {μ : j.Tracks → ℝ} {I J K S : Finset (Fin b.N)} {C : Fin b.N → ℝ}
    {o u : j.Point}

def crossAct (j : PathGrid b τ) (I J : Finset (Fin b.N)) (r : j.Path) (u : j.Point) :=
  (∑ i ∈ I, ∑ k ∈ J, j.dipoleAct r u i k) / (2*b.density)

def crossToll (j : PathGrid b τ) (T : ℝ) (C : Fin b.N → ℝ)
    (I J : Finset (Fin b.N)) (o u : j.Point) :=
  (∑ i ∈ I, ∑ k ∈ J, j.toll T C o u i k) / (2*b.density)

def internalToll (j : PathGrid b τ) (T : ℝ) (C : Fin b.N → ℝ)
    (I : Finset (Fin b.N)) (o u : j.Point) :=
  doubleLayer I (j.toll T C o u) / (4*b.density)

theorem ClockOK.cross (h : j.ClockOK T) (hm : ∀ x, 0 ≤ μ x) (hp : ∀ i, 0 ≤ C i)
    (hd : Disjoint I J)
    (hi : ∀ i ∈ I, j.secured T μ i) (hj : ∀ k ∈ J, j.secured T μ k)
    (hs : ∀ i ∈ I, ∀ k ∈ J, j.settles T C μ o i k) (u : j.Point) :
    Paid μ (fun x ↦ j.crossAct I J (bringHome o x) u) (j.crossToll T C I J o u) := by
  unfold crossAct crossToll
  refine Paid.divide (Paid.total (G:=fun i x ↦ ∑ k ∈ J, j.dipoleAct (bringHome o x) u i k)
    I fun i hI ↦ ?_) (mul_pos zero_lt_two b.density_pos)
  exact Paid.total (G:=fun k x ↦ j.dipoleAct (bringHome o x) u i k) J
    fun k hJ ↦ h.pay hm hp (hi i hI) (hj k hJ)
      (fun e ↦ Finset.disjoint_left.mp hd hI (e.symm ▸ hJ)) (hs i hI k hJ) u

theorem ClockOK.internal (h : j.ClockOK T) (hm : ∀ x, 0 ≤ μ x) (hp : ∀ i, 0 ≤ C i)
    (hi : ∀ i ∈ I, j.secured T μ i) (hs : ∀ i ∈ I, j.freeSlot T μ i (C i))
    (o u : j.Point) :
    Paid μ (fun x ↦ j.jointAct I (bringHome o x) u) (j.internalToll T C I o u) := by
  unfold jointAct internalToll doubleLayer
  refine Paid.divide (Paid.total (G:=fun i x ↦ ∑ k ∈ I.erase i, j.dipoleAct (bringHome o x) u i k)
    I fun i hI ↦ ?_) (mul_pos (by norm_num) b.density_pos)
  refine Paid.total (G:=fun k x ↦ j.dipoleAct (bringHome o x) u i k) (I.erase i)
    fun k hk ↦ h.pay hm hp (hi i hI) (hi k (mem_erase.mp hk).2)
      (mem_erase.mp hk).1.symm ?_ u
  exact Or.inr (Or.inl (hs i hI))

end PathGrid

end CoulombBEC
