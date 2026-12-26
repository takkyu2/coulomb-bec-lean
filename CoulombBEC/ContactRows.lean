module

public import CoulombBEC.AmbientInteraction

/-!
# Both endpoint charges of every local interaction stay near the contact set
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

open Curve

variable {b : Box} {τ D T : ℝ} {m : ℕ} {P Q : Curve b D m}
  {s t : Finset (Fin b.N)} {j : PathGrid b τ} {o u : j.Point}

variable {I S U : Finset (Fin b.N)} {L : ℝ} {C : Fin b.N → ℝ}

def Neighbors (j : PathGrid b τ) (I : Finset (Fin b.N)) (o : j.Point)
    (S U : Finset (Fin b.N)) (T : ℝ) :=
  ∀ i ∈ S, ∀ k ∈ I, j.within (2+2*T) (o i) (o k) → k ∈ U

theorem toll_nonneg (hl : 1 < b.side/2) (ht : 1 ≤ T) (hc : ∀ i, 0 ≤ C i)
    (i k : Fin b.N) : 0 ≤ j.toll T C o u i k :=
  add_nonneg (j.edgeFloor_nn hl ht ..) (mul_nonneg (flag_nn _) (add_nonneg (hc i) (hc k)))

namespace AmbientRows

variable (h : j.AmbientRows I o u L)

include h

theorem paid (ht : 0 < T) (hc : ∀ i, 0 ≤ C i)
    (hs : S ⊆ U) (hu : U ⊆ I) (hn : j.Neighbors I o S U T) :
    (∑ i ∈ S, ∑ k ∈ I, j.touch T (o i) (o k) * C k) ≤
      degreeCost T L * ∑ k ∈ U, C k := by
  rw [sum_comm]
  have hh : (∑ k ∈ U, ∑ i ∈ S, j.touch T (o i) (o k) * C k) =
      ∑ k ∈ I, ∑ i ∈ S, j.touch T (o i) (o k) * C k := by
    refine sum_subset hu ?_
    intro k hk hku
    refine sum_eq_zero fun i hi ↦ ?_
    rw [touch,flag,ite_eq_right (fun he ↦ hku (hn i hi k hk he)),zero_mul]
  rw [← hh,mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hc k)
  refine le_trans ?_ (h.degree ht (o k))
  simp_rw [touch_flip j T (o k)]
  exact sum_le_sum_of_subset_of_nonneg (hs.trans hu) fun _ _ _ ↦ flag_nn _

theorem charged (ht : 0 < T) (hc : ∀ i, 0 ≤ C i)
    (hs : S ⊆ U) (hu : U ⊆ I) (hn : j.Neighbors I o S U T) :
    (∑ i ∈ S, ∑ k ∈ I, j.toll T C o u i k) ≤
      ambientCost T L * S.card + 2*degreeCost T L * ∑ k ∈ U, C k := by
  have he : (∑ i ∈ S, ∑ k ∈ I, j.edgeFloor T (o i) (o k) (u i) (u k)) ≤
      ambientCost T L * S.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using
      sum_le_sum (s:=S) fun i _ ↦ h.edge ht (o i) (u i)
  have hf : (∑ i ∈ S, ∑ k ∈ I, j.touch T (o i) (o k) * C i) ≤
      degreeCost T L * ∑ k ∈ U, C k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ hc i)) (degreeCost_nn _ h.nonneg))
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.degree ht _) (hc i)
  simp only [toll,mul_add,sum_add_distrib]
  linarith only [he,hf,h.paid ht hc hs hu hn]

end AmbientRows

end PathGrid

end CoulombBEC
