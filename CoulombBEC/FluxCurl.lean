module

public import CoulombBEC.RelativeTensor
public import CoulombBEC.StrainAssembly
public import CoulombBEC.PlaneFlux

/-!
# Removing the skew divergence with relative test functions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {a c : Axis N} {U V W : FieldFn N}

namespace WaveFrame
variable (A : WaveFrame ℓ f) (B : WaveFrame ℓ g)

theorem flux_curl (ha : AxisJet ℓ a U V) (hc : AxisJet ℓ c U W) :
    A.flux B a W - A.flux B c V =
      2 * (testPair U (B.D c) (A.D a) - testPair U (B.D a) (A.D c)) := by
  have h₁ := hc.by_parts (B.diff2 a c) (A.diff c)
  have h₂ := hc.by_parts (B.diff c) (A.diff2 a c)
  rw [B.mixed_left c a] at h₁
  rw [A.mixed_symm c a] at h₂
  rw [flux,flux]
  linear_combination -h₁ - h₂ + ha.by_parts (B.diff2 c a) (A.diff a) +
    ha.by_parts (B.diff a) (A.diff2 c a)

end WaveFrame

structure SkewJet (ℓ : ℝ) (N : ℕ) where
  val : Axis N → Axis N → FieldFn N
  d : Axis N → Axis N → FieldFn N
  skew : ∀ a c, val c a = - val a c
  diff : ∀ a c, AxisJet ℓ c (val a c) (d a c)

namespace SkewJet
variable (M : SkewJet ℓ N)

theorem row (a c : Axis N) : AxisJet ℓ a (M.val a c) ((-1:ℂ) • M.d c a) := by
  have he := (M.diff c a).smul (-1)
  rwa [M.skew a c,neg_one_smul,neg_neg] at he

def div (a : Axis N) := ∑ c, M.d a c

theorem bounded (a : Axis N) : BoundedWave (M.div a) :=
  BoundedWave.sum fun c _ ↦ (M.diff a c).coeff

end SkewJet

namespace WaveFrame
variable {b : Box} {ψ z : Amp b.N} (A : WaveFrame b.side ψ) (B : WaveFrame b.side z)
  (M : SkewJet b.side b.N)

theorem curl_relative (h : Ground b ψ) (hz : Domain b.side z) (a c : Axis b.N) :
    A.flux B a (M.d a c) + A.flux B c (M.d c a) =
      -2 * (testPair (M.val a c) (A.rel B a) (A.D c) +
            testPair (M.val c a) (A.rel B c) (A.D a)) := by
  have he := A.flux_curl B (M.row a c) (M.diff a c)
  have hu := (M.diff a c).val
  rw [A.flux_smul,A.score_pair B h hz c hu (A.first a).lp,A.score_pair B h hz a hu (A.first c).lp,
    (A.normal h a).ratio_move,(A.normal h c).ratio_move,ratioProd_swap A.val (A.D c) (A.D a)] at he
  rw [M.skew a c,← neg_one_smul ℂ (M.val a c),testPair_smul]
  linear_combination he

def curlField (a : Axis b.N) : FieldFn b.N := M.div a * A.val +
  (2:ℂ) • ∑ c, M.val a c * A.D c

theorem curl_finite : FiniteField (A.curlField M) :=
  fun a ↦ ((M.bounded a).lp A.base.lp).add
    ((memLp_finsetSum' _ fun c _ ↦ (M.diff a c).val.lp (A.first c).lp).const_mul _)

theorem curl_zero (h : Ground b ψ) (hz : Domain b.side z) :
    A.fluxFunctional B (A.curlField M) = 0 := by
  have hr := (A.rel_form B h hz).1
  have he (a : Axis b.N) : wavePair (A.rel B a) (A.curlField M a) =
      ∑ c, (A.flux B a (M.d a c) + 2 * testPair (M.val a c) (A.rel B a) (A.D c)) := by
    have hh (c : Axis b.N) (_ : c ∈ univ) := (M.diff a c).val.lp (A.first c).lp
    unfold curlField
    erw [wavePair_right_add ((M.bounded a).lp A.base.lp) ((memLp_finsetSum' _ hh).const_mul (2:ℂ))
      (hr a),wavePair_smul,← A.flux_pair B h a (M.bounded a),wavePair_big (hr a) hh,
      SkewJet.div,A.flux_sum B a (fun c _ ↦ (M.diff a c).coeff),mul_sum]
    rw [← sum_add_distrib]
    rfl
  rw [fluxFunctional]
  simp_rw [he]
  suffices he' : -(∑ a, ∑ c, (A.flux B a (M.d a c) +
      2 * testPair (M.val a c) (A.rel B a) (A.D c))) =
      ∑ a, ∑ c, (A.flux B a (M.d a c) + 2 * testPair (M.val a c) (A.rel B a) (A.D c)) by
    linear_combination -he'/2
  rw [← sum_neg_distrib,sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  linear_combination -(A.curl_relative B M h hz a c)

end WaveFrame

end CoulombBEC
