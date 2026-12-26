module

public import CoulombBEC.ScheduleBounds
public import CoulombBEC.UniformTwist

/-!
# Uniform moment estimate for time-dependent particle tilts, including mesh-dependent amplitudes
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I : Type} {b : Box} {E ρ s : ℝ} {m : ℕ+} {n : ℕ}

def AdmitsTilts (b : Box) (E s : ℝ) :=
  0 < s ∧ ∀ (U : Torus b.N → ℝ) (B : ℝ), BoxSmooth b.side U →
    (∀ X, realDir b.side U X ≤ B) →
    KernelCap (twistedStep b.side s U (boltzWeight b E s)) (exp (s*(1+2*B)))

theorem Bottom.admits (h : Bottom b E) (hl : 1 < b.side/2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), AdmitsTilts b E s := by
  filter_upwards [self_mem_nhdsWithin,h.uniform_twist hl] with t ht hh
  exact ⟨ht,hh⟩

def EdgeCap (b : Box) (E s ρ : ℝ) (m : ℕ+) (U : Torus b.N → ℝ) (B : ℝ) :=
  MatrixCap (edgeTwist (gridWave U m) (interiorLink (gridFree b.side s m)
    (gridWeight b E s ρ m))) (exp (s*(2+2*B))) ∧
  MatrixCap (edgeTwist (gridWave U m) (gridFree b.side s m)) (exp (s*(2+2*B)))

theorem AdmitsTilts.finite (h : AdmitsTilts b E s) (hl : 1 < b.side/2)
    {U : Torus b.N → ℝ} {B : ℝ} (hu : BoxSmooth b.side U) (hb : ∀ X, realDir b.side U X ≤ B) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ m : ℕ+ in atTop, EdgeCap b E s ρ m U B := by
  have hi := h.2 U B hu hb
  have ht : 0 ≤ B := (realDir_nn b.side U 0).trans (hb 0)
  have h₁ : exp (s*(1+2*B)) < exp (s*(2+2*B)) :=
    exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) h.1)
  have h₂ : exp (s*B) < exp (s*(2+2*B)) :=
    exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) h.1)
  have hc := hu.cont b.side_pos
  filter_upwards [cap_rows hl E h.1 hc (sub_pos.mpr h₁)] with r hr
  filter_upwards [hr,continuous_rows (twistedHeat_cont b.side_pos h.1 hc)
    (sub_pos.mpr h₂)] with l ha hh
  unfold EdgeCap
  rw [← grid_step_twist,← grid_free_twist]
  exact ⟨hi.slack h₁ ha,(free_twist_bound b.side_pos h.1 hu hb).slack h₂ hh⟩

theorem timed_exponent {U : Fin (n+1) → Torus b.N → ℝ} {D : Fin (n+1) → ℝ}
    (h : ∀ i, EdgeCap b E s ρ m (U i) (D i)) (f g : Sites b.N m → ℝ) :
    (𝔼 x, bridgeChain (gridFree b.side s m) (gridWeight b E s ρ m) f g x *
      exp (pathDiff (fun i ↦ gridWave (U i) m) x)) ≤
        exp (2*((n:ℝ)+1)*s + 2*s*∑ i, D i) * rms f * rms g := by
  have hh := bridge_exponent f g (fun i ↦ gridWave (U i) m)
    (fun i : Fin n ↦ s*(2+2*D i.castSucc)) (s*(2+2*D (Fin.last n)))
    (fun i ↦ (h i.castSucc).1) (h (Fin.last n)).2
  have he : (∑ i : Fin n, s*(2+2*D i.castSucc))+s*(2+2*D (Fin.last n)) =
      2*((n:ℝ)+1)*s + 2*s*∑ i, D i := by
    rw [Fin.sum_univ_castSucc D,← mul_sum,sum_add_distrib,← mul_sum,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [he] at hh
  exact hh

end CoulombBEC
