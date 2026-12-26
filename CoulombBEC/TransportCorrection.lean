module

public import CoulombBEC.StrainAddition
public import CoulombBEC.StrainAssembly
public import CoulombBEC.SmoothChange

/-!
# The corrected scalar and the remaining kinetic and force vector fields
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ z : Amp b.N} {W Y : FieldFn b.N} {F D : VectorWave b.N}
    {E E' : ℝ}

namespace StrainJet

variable {N : ℕ} {ℓ : ℝ} (v : StrainJet ℓ N)

def correction (F : VectorWave N) := v.scalar + (-2:ℂ) • v.drag F

end StrainJet

namespace WaveFrame

variable (A : WaveFrame b.side ψ) (B : WaveFrame b.side z) (v : StrainJet b.side b.N)

def transportError (L R : FieldFn b.N) (ω : ℝ) :=
  2 * A.secondChange B v L R + (ω:ℂ) * A.firstChange B v L R

def transportField (F D : VectorWave b.N) : VectorWave b.N :=
  (2:ℂ) • (A.kineticField v - fun a ↦ v.twist F a * A.val) + (fun a ↦ D a * A.val)

theorem transport_finite (h : Ground b ψ) (hf : ∀ a, BoundedWave (F a))
    (hd : ∀ a, BoundedWave (D a)) : FiniteField (A.transportField v F D) :=
  (((A.kinetic_finite v h).sub (vec_lp (v.twist_bdd hf) A.base.lp)).smul _).add (vec_lp hd A.base.lp)

theorem transport_identity (h : Ground b ψ) (hz : Eigen b (form b.side z) z)
    (ha : A.Solves (form b.side ψ) (W+Y)) (hb : B.Solves (form b.side z) (W+Y))
    (hd : ∀ a, AxisJet b.side a W (F a)) (hr : ∀ x, conj (W x) = W x)
    (hx : ∀ a, AxisJet b.side a (v.correction F) (D a))
    (hy : MemLp (Y*A.val) 2 volume) (hy' : MemLp (Y*B.val) 2 volume) :
    (gap b ψ z:ℂ)^2 * A.displacementPair B v =
      A.fluxFunctional B (A.transportField v F D) +
        A.transportError B v (Y*B.val) (Y*A.val) (gap b ψ z) := by
  have hf a := (hd a).coeff
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.mp b.particles
  have hm := (hd (j,0)).val
  have hl := hm.lp B.base.lp
  have hn := hm.lp A.base.lp
  have ht := vec_lp (v.twist_bdd hf) A.base.lp
  have hu := A.kinetic_finite v h
  have hv := vec_lp (fun a ↦ (hx a).coeff) A.base.lp
  have he := A.first_commutator B h.eigen hz hx
  rw [StrainJet.correction,testPair_add v.scalar_bdd ((v.drag_bdd hf).smul _)
    B.base.lp A.base.lp,testPair_smul] at he
  rw [gap,A.double_identity B v ha hb,add_mul,add_mul,A.first_add B v hl hn hy' hy,
    A.second_add B v hl hn hy' hy,A.first_potential B v hd hr,A.second_potential B v hd hr,
    transportField,A.functional_add B h hz.1 ((hu.sub ht).smul _) hv,A.functional_smul,
    A.functional_sub B h hz.1 hu ht,A.kinetic_functional B v h hz.1,
    A.functional_coeff B h (v.twist_bdd hf),A.functional_coeff B h (fun a ↦ (hx a).coeff),
    transportError]
  linear_combination he

end WaveFrame

end CoulombBEC
