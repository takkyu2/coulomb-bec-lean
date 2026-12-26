module

public import CoulombBEC.FieldLinear
public import CoulombBEC.DoubleIdentity

/-!
# Position vector field representing the whole kinetic correction
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f : Amp N}

namespace WaveFrame

variable (A : WaveFrame ℓ f) (v : StrainJet ℓ N)

def strainRow (c k : Axis N) (Z T : FieldFn N) : FieldFn N :=
  (2:ℂ) • (Z * A.H c k) + T * A.D c

def strainLog (a c : Axis N) (Z : FieldFn N) := Z * ratioProd A.val (A.D a) (A.D c)

def strainPiece (a c k : Axis N) :=
  (A.strainRow c k (v.dd a c k) (v.ddd a c k) +
    A.strainRow c k (v.dd c a k) (v.ddd c a k)) -
  (A.strainLog c k (v.dd c k a) + A.strainLog k c (v.dd c k a))

def kineticField (a : Axis N) := ∑ c, ∑ k, A.strainPiece v a c k

theorem row_lp {Z T : FieldFn N} (c k : Axis N)
    (hz : BoundedWave Z) (ht : BoundedWave T) :
    MemLp (A.strainRow c k Z T) 2 volume :=
  ((hz.lp (A.second c k).lp).const_mul (2:ℂ)).add (ht.lp (A.first c).lp)

end WaveFrame

namespace WaveFrame

variable {b : Box} {ψ z : Amp b.N} (A : WaveFrame b.side ψ) (B : WaveFrame b.side z)
  (v : StrainJet b.side b.N)

theorem log_lp (h : Ground b ψ) {Z : FieldFn b.N} (a c : Axis b.N) (hz : BoundedWave Z) :
    MemLp (A.strainLog a c Z) 2 volume :=
  hz.lp ((h.log_fourth A.base A.first).1 c a)

theorem piece_lp (h : Ground b ψ) (a c k : Axis b.N) :
    MemLp (A.strainPiece v a c k) 2 volume :=
  ((A.row_lp c k (v.third a c k).val (v.third a c k).coeff).add
    (A.row_lp c k (v.third c a k).val (v.third c a k).coeff)).sub
    ((A.log_lp h c k (v.third c k a).val).add (A.log_lp h k c (v.third c k a).val))

theorem kinetic_finite (h : Ground b ψ) : FiniteField (A.kineticField v) := by
  intro a
  unfold kineticField
  exact memLp_finsetSum' _ fun c _ ↦ memLp_finsetSum' _ fun k _ ↦ A.piece_lp v h a c k

theorem row_pair {Z T X : FieldFn b.N} (c k : Axis b.N)
    (hz : BoundedWave Z) (ht : BoundedWave T) (hx : MemLp X 2 volume) :
    wavePair X (A.strainRow c k Z T) = 2*testPair Z X (A.H c k) + testPair T X (A.D c) := by
  unfold strainRow
  erw [wavePair_right_add ((hz.lp (A.second c k).lp).const_mul (2:ℂ)) (ht.lp (A.first c).lp) hx,
    wavePair_smul]
  rfl

theorem piece_pair (h : Ground b ψ) (hz : Domain b.side z) (a c k : Axis b.N) :
    wavePair (A.rel B a) (A.strainPiece v a c k) =
     (wavePair (A.rel B a) (A.strainRow c k (v.dd a c k) (v.ddd a c k)) +
      wavePair (A.rel B a) (A.strainRow c k (v.dd c a k) (v.ddd c a k))) -
     (wavePair (A.rel B a) (A.strainLog c k (v.dd c k a)) +
      wavePair (A.rel B a) (A.strainLog k c (v.dd c k a))) := by
  have hr := (A.rel_form B h hz).1 a
  have h₁ := A.row_lp c k (v.third a c k).val (v.third a c k).coeff
  have h₂ := A.row_lp c k (v.third c a k).val (v.third c a k).coeff
  have h₃ := A.log_lp h c k (v.third c k a).val
  have h₄ := A.log_lp h k c (v.third c k a).val
  unfold strainPiece
  erw [wavePair_sub hr (h₁.add h₂) (h₃.add h₄)]
  exact congrArg₂ (· - ·) (wavePair_right_add h₁ h₂ hr) (wavePair_right_add h₃ h₄ hr)

end WaveFrame

end CoulombBEC
