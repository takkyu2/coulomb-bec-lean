module

public import CoulombBEC.OneLabelTest
public import CoulombBEC.FiniteMarginals

/-!
# Tensorization of path observables indexed by one option per label
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Ω : Type} {T N n : ℕ} {m : ℕ+} {ℓ E s ρ : ℝ} {b : Box}

def oneTrack (y : Fin (T+1) → Sites N m) (i : Fin N) (j : Fin (T+1)) : Site :=
  meshSite (y j i)

def traceOption (U : Ω → Fin T → Site → ℝ) (F : Ω → Site → ℝ)
    (w : Ω) (y : Fin (T+1) → Site) :=
  F w (y 0) * F w (y (Fin.last T)) * exp (pathDiff (U w) y)

def traceTilt (U : Ω → Fin T → Site → ℝ) (a : Fin N → Ω) (t : Fin T) (X : Torus N) :=
  ∑ i, U (a i) t (site X i)

def traceEnd (u : Sites N m → ℝ) (F : Ω → Site → ℝ)
    (a : Fin N → Ω) (x : Sites N m) := u x * ∏ i, F (a i) (meshSite (x i))

theorem traceTilt_diff (U : Ω → Fin T → Site → ℝ) (a : Fin N → Ω)
    (y : Fin (T+1) → Sites N m) :
    pathDiff (fun t ↦ gridWave (traceTilt U a t) m) y =
      ∑ i, pathDiff (U (a i)) (oneTrack y i) := by
  unfold pathDiff gridWave traceTilt
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  rfl

theorem traceOption_prod (U : Ω → Fin (n+1) → Site → ℝ) (F : Ω → Site → ℝ)
    (u : Sites b.N m → ℝ) (a : Fin b.N → Ω) (y : Fin (n+2) → Sites b.N m) :
    ensemble b E s ρ u y * ∏ i, traceOption U F (a i) (oneTrack y i) =
    bridgeChain (gridFree b.side s m) (gridWeight b E s ρ m)
      (traceEnd u F a) (traceEnd u F a) y * exp (pathDiff (fun t ↦ gridWave (traceTilt U a t) m) y) := by
  rw [traceTilt_diff,Real.exp_sum]
  simp only [traceOption,prod_mul_distrib,ensemble,bridgeChain,traceEnd,oneTrack]
  ring

theorem traceEnd_sq (F : Ω → Site → ℝ) (P : Ω → ℝ)
    (u : Sites N m → ℝ) (a : Fin N → Ω) :
    exp (∑ i, P (a i)) * (rms (traceEnd u F a))^2 =
      𝔼 x, u x ^ 2 * ∏ i, (exp (P (a i)) * (F (a i) (meshSite (x i)))^2) := by
  rw [rms_sq,mul_expect]
  apply expect_congr rfl
  intro x _
  rw [Real.exp_sum,traceEnd,mul_pow,← prod_pow,prod_mul_distrib]
  ring

theorem traceTilt_cap (h : AdmitsTilts b E s) (hl : 1 < b.side/2)
    {U : Ω → Fin T → Site → ℝ} {B : Ω → Fin T → ℝ}
    (hu : ∀ (w : Ω) (t : Fin T) (i : Fin b.N),
      LabelTest b.side i (fun X ↦ U w t (site X i)) (B w t))
    (a : Fin b.N → Ω) (t : Fin T) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ l : ℕ+ in atTop,
      EdgeCap b E s r l (traceTilt U a t) (∑ i, B (a i) t) := by
  have hh := label_collect b.side_pos (fun i ↦ hu (a i) t i)
  exact h.finite hl hh.1 hh.2

end CoulombBEC
