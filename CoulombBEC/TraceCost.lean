module

public import CoulombBEC.TraceOptions

/-!
# Summing all labelled exponential estimates before counting particles
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Ω : Type} {N n : ℕ} {m : ℕ+} {E s ρ : ℝ} {b : Box}
    {U : Ω → Fin (n+1) → Site → ℝ} {B : Ω → Fin (n+1) → ℝ} {P : Ω → ℝ}

theorem trace_cost (a : Fin b.N → Ω)
    (ht : ((n:ℝ)+1)*s ≤ 1) (hp : ∀ w, 2*s*(∑ t, B w t) ≤ P w)
    (hc : ∀ t, EdgeCap b E s ρ m (traceTilt U a t) (∑ i, B (a i) t))
    (F : Ω → Site → ℝ) (u : Sites b.N m → ℝ) :
    (𝔼 y, ensemble b E s ρ u y * ∏ i, traceOption U F (a i) (oneTrack y i)) ≤
      exp 2 * 𝔼 x, u x ^ 2 * ∏ i, (exp (P (a i)) * (F (a i) (meshSite (x i)))^2) := by
  simp_rw [traceOption_prod]
  apply (timed_exponent hc _ _).trans
  rw [← traceEnd_sq F P u a,← mul_assoc,← exp_add,mul_assoc,← sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply exp_le_exp.mpr
  rw [sum_comm, mul_sum]
  exact add_le_add (by linarith) (sum_le_sum fun i _ ↦ hp (a i))

theorem avg_sum {A I : Type} [Fintype A] [Fintype I] (f : A → I → ℝ) :
    (𝔼 x, ∑ i, f x i) = ∑ i, 𝔼 x, f x i := by
  simp only [expect_eq_sum_div_card,← sum_div]
  rw [sum_comm]

theorem avg_options {A : Type} [Fintype A] [Fintype Ω] (w : A → ℝ)
    (f : A → Fin N → Ω → ℝ) :
    (𝔼 x, w x * ∏ i, ∑ a, f x i a) =
      ∑ a : Fin N → Ω, 𝔼 x, w x * ∏ i, f x i (a i) := by
  classical
  simp_rw [Fintype.prod_sum,mul_sum]
  rw [avg_sum]

def OptionBound [Fintype Ω] (b : Box) (E s ρ : ℝ) (m : ℕ+)
    (U : Ω → Fin (n+1) → Site → ℝ) (P : Ω → ℝ) :=
  ∀ (F : Ω → Site → ℝ) (u : Sites b.N m → ℝ),
    (𝔼 y, ensemble b E s ρ u y * ∏ i, ∑ w, traceOption U F w (oneTrack y i)) ≤
      exp 2 * 𝔼 x, u x ^ 2 * ∏ i, ∑ w, (exp (P w) * (F w (meshSite (x i)))^2)

theorem AdmitsTilts.options [Fintype Ω] (h : AdmitsTilts b E s) (hl : 1 < b.side/2)
    (ht : ((n:ℝ)+1)*s ≤ 1) (hp : ∀ w, 2*s*(∑ t, B w t) ≤ P w)
    (hu : ∀ (w : Ω) (t : Fin (n+1)) (i : Fin b.N),
      LabelTest b.side i (fun X ↦ U w t (site X i)) (B w t)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ l : ℕ+ in atTop, OptionBound b E s r l U P := by
  classical
  have hh := eventually_all.mpr fun a ↦
    eventually_all.mpr fun t ↦ traceTilt_cap h hl hu a t
  filter_upwards [hh] with r hr
  filter_upwards [eventually_all.mpr fun a ↦ eventually_all.mpr (hr a)] with l hc
  intro F u
  rw [avg_options,avg_options,mul_sum]
  exact sum_le_sum fun a _ ↦ trace_cost a ht hp (hc a) F u

end CoulombBEC
