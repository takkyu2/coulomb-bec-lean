module

public import CoulombBEC.LongTracks
public import CoulombBEC.DensityVariation

/-!
# Finite path spaces at fixed total heat time
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

def clockStep (τ : ℝ) (D : ℕ) := τ / 2^D
def clockInterior (D : ℕ) := 2^D - 1

theorem clock_steps (D : ℕ) : clockInterior D + 1 = 2^D :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem clock_time (τ : ℝ) (D : ℕ) : ((clockInterior D:ℝ)+1) * clockStep τ D = τ := by
  have h : (clockInterior D:ℝ)+1 = 2^D := by exact_mod_cast clock_steps D
  rw [h,clockStep,mul_div_cancel₀ τ (by positivity)]

theorem clock_zero {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (clockStep τ) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).const_div_atTop τ,Eventually.of_forall fun D ↦ ?_⟩
  exact show 0 < τ/2^D by positivity

structure PathGrid (b : Box) (τ : ℝ) where
  err : ℝ
  depth : ℕ
  cap : ℝ
  m : ℕ+
  u : Sites b.N m → ℝ

variable {b : Box} {τ E : ℝ}

namespace PathGrid

variable (j : PathGrid b τ)
def n := clockInterior j.depth
def s := clockStep τ j.depth
theorem dyadic : j.n+1 = 2^j.depth := clock_steps _
theorem duration : ((j.n:ℝ)+1)*j.s = τ := clock_time _ _
theorem step_pos (hτ : 0 < τ) : 0 < j.s := by unfold s clockStep; positivity
theorem inner_duration (hτ : 0 < τ) : j.n*j.s ≤ τ := by
  linarith only [j.duration,j.step_pos hτ]

abbrev Point := Sites b.N j.m
abbrev Path := Fin (j.n+2) → j.Point
def weight (E : ℝ) : j.Path → ℝ := ensemble b E j.s j.cap j.u
def start (y : j.Path) := y 0
def finish (y : j.Path) := y (Fin.last (j.n+1))
def terminal (H : Torus b.N → ℝ) := 𝔼 x, j.u x^2 * H (meshConfig x)
def average (E : ℝ) (H : j.Path → ℝ) := 𝔼 y, j.weight E y * H y
def Valid (E : ℝ) := GroundMesh b E j.s j.cap j.m j.u j.err
def Near (F : FieldFn b.N) := EndpointNear j.u F j.err
def Ready (E : ℝ) := j.Valid E ∧ 0 < j.err ∧ j.err ≤ 1 ∧ 0 < j.cap

theorem Valid.positive {j : PathGrid b τ} (h : j.Valid E) (hτ : 0 < τ) (y : j.Path) :
    0 < j.weight E y := h.1.positive (j.step_pos hτ) E j.cap y

theorem Valid.rms_eq {j : PathGrid b τ} (h : j.Valid E) : rms j.u = 1 := h.2.1

end PathGrid

end CoulombBEC
