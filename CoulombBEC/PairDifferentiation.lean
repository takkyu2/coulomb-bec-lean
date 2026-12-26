module

public import CoulombBEC.PairDependence

/-!
# Derivatives of ordered pair sums and their first phase modulation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {i j : Fin N} {U : Fin N → Fin N → FieldFn N}

def twoBody (U : Fin N → Fin N → FieldFn N) : FieldFn N := ∑ e ∈ pairSet N, U e.1 e.2

theorem twoBody_smooth (h : ∀ i j, BoxSmooth ℓ (U i j)) : BoxSmooth ℓ (twoBody U) :=
  BoxSmooth.sum fun _ _ ↦ h _ _

theorem pairSign_zero {k : Fin N} (hk : k ∈ spectators i j) : pairSign i j k = 0 := by
  simp [pairSign,(mem_spectators.mp hk).1,(mem_spectators.mp hk).2]

theorem twoBody_endpoint (hl : 0 < ℓ) (hs : ∀ i j, BoxSmooth ℓ (U i j))
    (ho : ∀ i j, i ≠ j → PairLocal i j (U i j)) (a : Axis N) :
    pD ℓ a (twoBody U) = ∑ j ∈ univ.erase a.1,
      (pD ℓ a (U a.1 j) + pD ℓ a (U j a.1)) := by
  rw [twoBody,BoxSmooth.p_sum (fun e _ ↦ hs e.1 e.2) hl,pairSet_endpoints _ a.1]
  refine add_eq_left.mpr (sum_eq_zero fun e he ↦ ?_)
  split
  · have hn := (mem_filter.mp he).2
    rw [(ho _ _ hn).sign hn ℓ a,pairSign_zero ‹_›,Complex.ofReal_zero,zero_smul]
  rfl

theorem twoBody_derivative (hl : 0 < ℓ) (hs : ∀ i j, BoxSmooth ℓ (U i j))
    (ho : ∀ i j, PairLocal i j (U i j)) (he : ∀ i j, U j i = U i j) (a : Axis N) :
    pD ℓ a (twoBody U) = (2:ℂ) • ∑ j ∈ univ.erase a.1, pD ℓ a (U a.1 j) := by
  rw [twoBody_endpoint hl hs (fun i j _ ↦ ho i j),smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [he a.1 j]
  funext X
  exact (two_mul _).symm

theorem skew_derivative (ho : PairLocal i j (U i j)) (he : U j i = U i j)
    (hn : i ≠ j) (ℓ : ℝ) (a : Three) :
    pD ℓ (j,a) (U j i) = -pD ℓ (i,a) (U i j) := by
  rw [he,ho.sign hn ℓ (j,a)]
  simp [pairSign,hn.symm]

theorem shifted_derivative (ho : ∀ i j, PairLocal i j (U i j))
    (he : ∀ i j, i ≠ j → U j i = -U i j) (hn : i ≠ j) (ℓ : ℝ) (a : Three) :
    pD ℓ (j,a) (U j i) = pD ℓ (i,a) (U i j) := by
  have hh := (ho i j).sign hn ℓ (j,a)
  simp [pairSign,hn.symm] at hh
  rw [he i j hn,← neg_neg (pD ℓ (i,a) _),← hh]
  funext X
  simp [pD,axisD]

end CoulombBEC
