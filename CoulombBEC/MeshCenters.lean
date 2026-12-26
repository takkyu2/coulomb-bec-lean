module

public import CoulombBEC.DivisibleMesh
public import CoulombBEC.PopulationVariance

/-!
# Exact translation of masses at all coarse mesh points
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

variable {n : ℕ} [NeZero n] {m : ℕ+}

theorem mesh_refine (hd : n ∣ m.val) (a : Cell n) :
    ∃ r : Cell m.val, meshSite r = meshSite a := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨fun i ↦ ((k*(a i).val:ℕ) : ZMod m.val), ?_⟩
  funext i
  change ZMod.toAddCircle ((k*(a i).val:ℕ) : ZMod m.val) = ZMod.toAddCircle (a i)
  have ha : ZMod.toAddCircle (a i) =
      ((((a i).val:ℝ)/n : ℝ) : UnitAddCircle) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (a i)]
    rw [← Int.cast_natCast,ZMod.toAddCircle_intCast,Int.cast_natCast]
  rw [ha,← Int.cast_natCast,ZMod.toAddCircle_intCast,Int.cast_natCast,Nat.cast_mul]
  congr 1
  have hkp : 0 < k := Nat.pos_of_ne_zero (by
    intro h
    have : 0 < m.val := m.property
    rw [hk,h,mul_zero] at this
    omega)
  rw [hk,Nat.cast_mul,mul_comm (n:ℝ),mul_div_mul_left _ _ (by positivity)]

def moved (u : Site → ℝ) (a : Site) (z : Site) := u (z-a)

theorem moved_mean (hd : n ∣ m.val) (a : Cell n) (u : Site → ℝ) :
    normalizer m (moved u (meshSite a)) = normalizer m u := by
  obtain ⟨r,hr⟩ := mesh_refine hd a
  refine Fintype.expect_equiv (Equiv.subRight r) _ _ (fun x ↦ ?_)
  simp only [raw,moved,Equiv.subRight_apply,map_sub,hr]

end Fluct

end CoulombBEC
