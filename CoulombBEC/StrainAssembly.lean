module

public import CoulombBEC.StrainField

/-!
# Reindexing the trace contribution as a single dual vector field
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

theorem tensor_reindex {ι : Type*} [Fintype ι] (r s u v : ι → ι → ι → ℂ) :
    (∑ a, ∑ c, ∑ k, ((r a c k + s a c k) - (u a c k + v a c k))) =
      ∑ a, ∑ c, ∑ k, ((s c a k - v k a c) + (r a c k - u k a c)) := by
  have he (w : ι → ι → ι → ℂ) : (∑ a, ∑ c, ∑ k, w k a c) = ∑ a, ∑ c, ∑ k, w a c k := by
    simp_rw [fun a ↦ sum_comm (s := univ) (t := univ) (f := fun c k ↦ w k a c)]
    rw [sum_comm]
  have hs : (∑ a, ∑ c, ∑ k, s c a k) = ∑ a, ∑ c, ∑ k, s a c k := sum_comm
  simp only [sum_sub_distrib,sum_add_distrib,he u,he v,hs]
  ring

theorem wavePair_big {N : ℕ} {ι : Type*} {s : Finset ι}
    {X : FieldFn N} {A : ι → FieldFn N} (hx : MemLp X 2 volume)
    (ha : ∀ i ∈ s, MemLp (A i) 2 volume) :
    wavePair X (∑ i ∈ s, A i) = ∑ i ∈ s, wavePair X (A i) := by
  rw [show (∑ i ∈ s, A i) = fun x ↦ ∑ i ∈ s, A i x by funext; rw [Finset.sum_apply]]
  exact wavePair_sum hx ha

namespace WaveFrame

variable {b : Box} {ψ z : Amp b.N} (A : WaveFrame b.side ψ) (B : WaveFrame b.side z)
  (v : StrainJet b.side b.N)

theorem kinetic_functional (h : Ground b ψ) (hz : Domain b.side z) :
    A.fluxFunctional B (A.kineticField v) = A.secondChange B v B.trace A.trace := by
  have hr := (A.rel_form B h hz).1
  have hx (a : Axis b.N) : wavePair (A.rel B a) (A.kineticField v a) =
      ∑ c, ∑ k, wavePair (A.rel B a) (A.strainPiece v a c k) := by
    rw [kineticField,wavePair_big (hr a) (fun c _ ↦ memLp_finsetSum' _ fun k _ ↦
      A.piece_lp v h a c k)]
    exact sum_congr rfl fun c _ ↦ wavePair_big (hr a) (fun k _ ↦ A.piece_lp v h a c k)
  rw [A.tensor_change B v h hz]
  simp only [fluxFunctional,hx,A.piece_pair B v h hz]
  refine (tensor_reindex
      (fun a c k ↦ wavePair (A.rel B a) (A.strainRow c k (v.dd a c k) (v.ddd a c k)))
      (fun a c k ↦ wavePair (A.rel B a) (A.strainRow c k (v.dd c a k) (v.ddd c a k)))
      (fun a c k ↦ wavePair (A.rel B a) (A.strainLog c k (v.dd c k a)))
      (fun a c k ↦ wavePair (A.rel B a) (A.strainLog k c (v.dd c k a)))).trans ?_
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ sum_congr rfl fun k _ ↦ ?_
  rw [A.row_pair a k (v.third a c k).val (v.third a c k).coeff (hr c),
    A.row_pair c k (v.third a c k).val (v.third a c k).coeff (hr a)]
  rfl

end WaveFrame

end CoulombBEC
