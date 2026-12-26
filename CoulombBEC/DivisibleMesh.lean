module

public import CoulombBEC.Refinements

/-!
# Taking a common spatial refinement of a prescribed coarse lattice
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ : ℝ} {f : Amp b.N} {A : Torus b.N → ℝ}

theorem Ground.mesh_multiple (h : Ground b f) (hf : RealWave (liftR A) f)
    (ha : ∀ X, 0 ≤ A X) (hl : 1 < b.side/2) (hτ : 0 < τ)
    {P : PathGrid b τ → Prop}
    (hh : ∀ᶠ j in refinements b τ (form b.side f) (liftR A), P j)
    (n : ℕ) [NeZero n] : ∃ j : PathGrid b τ, n ∣ j.m.val ∧ P j := by
  obtain ⟨ε,he',hε⟩ := ((in_refinements.mp hh).and self_mem_nhdsWithin).exists
  obtain ⟨D,hD,hd⟩ := (he'.and ((clock_zero hτ).eventually
    (h.finite_approximation hf ha hl hε hε))).exists
  obtain ⟨r,hr,hj⟩ := (hD.and hd).exists
  obtain ⟨l,hl'⟩ := eventually_atTop.1 (hr.and hj)
  let m : ℕ+ := ⟨n*l.val, Nat.mul_pos (NeZero.pos n) l.property⟩
  obtain ⟨hm,u,hu,hv⟩ := hl' m (show l.val ≤ n*l.val from Nat.le_mul_of_pos_left _ (NeZero.pos n))
  exact ⟨⟨ε,D,r,m,u⟩,⟨l.val,rfl⟩,hm u hu hv⟩

end CoulombBEC
