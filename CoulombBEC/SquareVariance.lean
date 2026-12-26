module

public import CoulombBEC.FieldSquare
public import CoulombBEC.CubicTotal

/-!
# Second moment of the centred sum of squared pair kernels
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {t : Finset Wave} {P : ℝ}

def lagCost (P : ℝ) := (2*P)^2 * modeBudget P ^ 2 * electricCost (2*P)

theorem field_mean_sq {N : ℕ} {f : Amp N} {G : FieldFn N} (h : RealWave G f)
    (t : Finset Wave) (c : Wave → ℝ) :
    ∑ i, expect G (fun X ↦ ‖fieldValue t c i X‖^2) = fieldPower t c f := by
  exact sum_congr rfl fun i _ ↦ (h.tagged t c i).norm_mul

theorem Ground.centered_square (h : Ground b ψ) (hF : RealWave F ψ)
    (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (ht : underRadius b.side P t)
    (hP : 0 < P) (hz : 0 ∉ t) (c : Wave → ℝ) (hc : ∀ q ∈ t, |c q| ≤ 1) :
    (∑ i, expect F (fun X ↦ ‖centredLag b P t c i X‖^2)) ≤
      b.volume^2 * ((b.N:ℝ)^2 * b.volume * lagCost P) := by
  let s := (waveBall b (2*P)).erase 0
  have hr : underRadius b.side (2*P) s :=
    fun p hp ↦ (waveBall_mem _ _ _).mp (mem_of_mem_erase hp)
  have hm := modeBudget_pos hP
  have hv := b.vol_pos
  have hh (p) (hp : p ∈ s) : lag t c p ^ 2 ≤
      (2*P)^2 * (b.volume * modeBudget P)^2 * green b.side p := by
    rw [green,mul_one_div,le_div_iff₀ (energy_pos b.side_pos (mem_erase.mp hp).1),mul_comm]
    exact mul_le_mul (hr p hp) (by
      simpa only [sq_abs,Box.volume] using pow_le_pow_left₀ (abs_nonneg _)
        ((lag_abs t c hc p).trans (ht.card b.side_pos hP hz)) 2)
      (sq_nonneg _) (sq_nonneg _)
  simp only [centredLag,field_mean_sq hF]
  exact (h.electric_scaled hl hd hr (by positivity)
    (by positivity : 0 < (2*P)^2 * (b.volume * modeBudget P)^2) hh).trans_eq
      (by unfold lagCost;ring)

end CoulombBEC
