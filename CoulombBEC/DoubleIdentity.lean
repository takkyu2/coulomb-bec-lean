module

public import CoulombBEC.StrainJet

/-!
# The exact second commutator of the symmetrized transport generator
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E E' : ℝ} {f g : Amp N} {W : FieldFn N}

namespace WaveFrame

variable (A : WaveFrame ℓ f) (B : WaveFrame ℓ g) (v : StrainJet ℓ N)

theorem virial (ha : A.Solves E W) (hb : B.Solves E' W) :
    ((E'-E:ℝ):ℂ) * A.displacementPair B v =
      2 * A.stressPair B v + testPair v.scalar B.val A.val +
        A.firstChange B v (W*B.val) (W*A.val) := by
  rw [← A.virial_trace B v,displacementPair,firstChange,firstChange,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun a _ ↦ ha.first hb (v.first a a)

theorem strain (ha : A.Solves E W) (hb : B.Solves E' W) :
    ((E'-E:ℝ):ℂ) * A.stressPair B v =
      A.secondChange B v B.trace A.trace + A.secondChange B v (W*B.val) (W*A.val) := by
  rw [stressPair,secondChange,secondChange,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [mul_add,ha.second hb (v.second a c c) (v.second a c a),
    ha.second hb (v.second a c a) (v.second a c c)]
  ring

theorem double_identity (ha : A.Solves E W) (hb : B.Solves E' W) :
    ((E'-E:ℝ):ℂ)^2 * A.displacementPair B v =
      2 * (A.secondChange B v B.trace A.trace + A.secondChange B v (W*B.val) (W*A.val)) +
      ((E'-E:ℝ):ℂ) * (testPair v.scalar B.val A.val + A.firstChange B v (W*B.val) (W*A.val)) := by
  linear_combination ((E'-E:ℝ):ℂ) * A.virial B v ha hb + 2 * A.strain B v ha hb

end WaveFrame

namespace WaveFrame

variable {b : Box} {ψ z : Amp b.N}
  (A : WaveFrame b.side ψ) (B : WaveFrame b.side z) (v : StrainJet b.side b.N)

theorem tensor_change (h : Ground b ψ) (hz : Domain b.side z) :
    A.secondChange B v B.trace A.trace =
    ∑ a, ∑ c, ∑ k, (A.adjustedTerm B c a k (v.dd a c k) (v.ddd a c k) +
      A.adjustedTerm B a c k (v.dd a c k) (v.ddd a c k)) := by
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ ?_
  rw [A.trace_second B (v.second a c) (v.third a c) c a,
      A.trace_second B (v.second a c) (v.third a c) a c,← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ A.relative_tensor B h hz c a k (v.third a c k)

end WaveFrame

end CoulombBEC
