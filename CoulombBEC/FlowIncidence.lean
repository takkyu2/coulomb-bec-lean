module

public import CoulombBEC.InfluenceKernel
public import CoulombBEC.ContactDifference

/-!
# Endpoint velocities and transposed derivatives measured against any incident edge
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {k l : Fin b.N} {e : Fin b.N × Fin b.N}

theorem Isolated.incident_order {N : ℕ} {ℓ σ : ℝ} {i j k l : Fin N} {X : Torus N}
    (h : Isolated ℓ σ i j X) (hk : k ∉ spectators i j) (hn : k ≠ l) :
    sep ℓ i j X ≤ sep ℓ k l X := le_of_not_gt fun he ↦ hk (h.closer hn he)

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem incident_value (hp : p ≠ 0) (he : e ∈ nearSet b.side (ε/2) R X)
    (hn : k ≠ l) (c : Three) :
    ‖closeFlow b R ε p e (k,c) X‖ ≤
      flowScale b p * influence b.side X e k * sep b.side k l X^2 := by
  have ha := (nearSet_family _ _ _ _ _ he).1
  by_cases hk : k ∈ spectators e.1 e.2
  · obtain ⟨i,j⟩ := e
    rw [flow_zero_spectator hk,Pi.zero_apply,norm_zero]
    exact mul_nonneg (mul_nonneg (flowScale_pos b hp).le
      (influence_nn b.side_pos _ _ _)) (sq_nonneg _)
  exact ((h.local_pairs.estimates X e he ha.pos).value (k,c)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.pos.le (ha.incident_order hk hn) 2)
      (mul_nonneg (flowScale_pos b hp).le (influence_nn b.side_pos _ _ _)))

theorem incident_transpose (hp : p ≠ 0) (he : e ∈ nearSet b.side (ε/2) R X)
    (hn : k ≠ l) (a : Axis b.N) (c : Three) :
    ‖pD b.side a (closeFlow b R ε p e (k,c)) X‖ ≤
      flowScale b p * (influence b.side X e a.1 * influence b.side X e k) * sep b.side k l X := by
  have ha := (nearSet_family _ _ _ _ _ he).1
  by_cases hk : k ∈ spectators e.1 e.2
  · obtain ⟨i,j⟩ := e
    rw [flow_zero_spectator hk,pD_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg (mul_nonneg (flowScale_pos b hp).le (mul_nonneg
      (influence_nn b.side_pos _ _ _) (influence_nn b.side_pos _ _ _))) (sep_nn b.side_pos _ _ _)
  have hu : influence b.side X e k = 1 := ha.on_pair hk
  rw [hu,mul_one]
  exact (h.first_entry he (k,c) a).trans
    (mul_le_mul_of_nonneg_left (ha.incident_order hk hn)
      (mul_nonneg (flowScale_pos b hp).le (influence_nn b.side_pos _ _ _)))

theorem incident_direct (hp : p ≠ 0) (he : e ∈ nearSet b.side (ε/2) R X)
    (hn : k ≠ l) (a : Axis b.N) (c : Three) :
    ‖pD b.side (k,c) (closeFlow b R ε p e a) X -
      pD b.side (l,c) (closeFlow b R ε p e a) X‖ ≤
      192*flowScale b p * (influence b.side X e a.1 *
        (influence b.side X e k + influence b.side X e l)) * sep b.side k l X := by
  have ha := (nearSet_family _ _ _ _ _ he).1
  by_cases hk : a.1 ∈ spectators e.1 e.2
  · obtain ⟨i,j⟩ := e
    obtain ⟨n,m⟩ := a
    rw [flow_zero_spectator hk,pD_zero,pD_zero,sub_self,norm_zero]
    have hi := influence_nn b.side_pos X (i,j)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (flowScale_pos b hp).le)
      (mul_nonneg (hi _) (add_nonneg (hi _) (hi _)))) (sep_nn b.side_pos _ _ _)
  have hu : influence b.side X e a.1 = 1 := ha.on_pair hk
  rw [hu,one_mul]
  exact h.first_difference hp he hn a c

end SmallBand

end CoulombBEC
