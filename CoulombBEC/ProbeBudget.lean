module

public import CoulombBEC.ExteriorCharge

/-!
# A priori multipliers for fixed-volume refinement and sparse changes of terminal labels
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ : ℝ}

theorem signal_cap (hl : 1 < b.side/2) (x : Site) :
    |fineSignal b.side x| ≤ cloudConstant 0 := by
  have hh := (fineSignal_band hl).bound b.side_pos zero_lt_one x
  simpa only [one_pow,div_one,one_mul] using hh

theorem field_cap (hl : 1 < b.side/2) (z : Site) (X : Torus b.N) :
    |smoothPotential b X z| ≤ cloudConstant 0 * b.volume := by
  rw [smoothPotential,abs_div,abs_of_pos b.density_pos,div_le_iff₀ b.density_pos]
  refine ((abs_sum_le_sum_abs ..).trans (sum_le_sum
    (fun _ _ ↦ signal_cap hl _))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,b.number]
  ring

theorem density_cap (b : Box) (z : Site) (X : Torus b.N) : localDensity b z X ≤ b.volume := by
  rw [localDensity,div_le_iff₀ b.density_pos,mul_comm,← b.number]
  refine (sum_le_sum (g:=fun _ ↦ (1:ℝ)) (fun i _ ↦ ?_)).trans_eq (by simp)
  have hp : 1 ≤ 1 + siteRadius b.side (site X i-z) := le_add_of_nonneg_right (radius_nn b.side_pos _)
  exact one_div_le_one_div_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) (Real.one_le_sqrt.mpr hp)) |>.trans_eq (one_div_one)

theorem sparse_field (hl : 1 < b.side/2) (z : Site) {X Y : Torus b.N}
    {s : Finset (Fin b.N)} (he : ∀ i ∉ s, site X i = site Y i) :
    |smoothPotential b X z - smoothPotential b Y z| ≤
      s.card * (2 * cloudConstant 0) / b.density := by
  rw [smoothPotential,smoothPotential,← sub_div,abs_div,abs_of_pos b.density_pos,← sum_sub_distrib,
    ← sum_subset (subset_univ s) (fun i _ hi ↦ by rw [he i hi,sub_self])]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ?_) b.density_pos.le
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ ↦ (abs_sub ..).trans
    ((add_le_add (signal_cap hl _) (signal_cap hl _)).trans_eq (by ring))

theorem sparse_probes (hl : 1 < b.side/2) (z : Site) (v : Space) {X Y : Torus b.N}
    {s : Finset (Fin b.N)} (he : ∀ i ∉ s, site X i = site Y i) :
    |fieldIncrement b z v X - fieldIncrement b z v Y| ≤
      s.card * (4 * cloudConstant 0) / b.density := by
  unfold fieldIncrement localOffset
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add (sparse_field hl _ he)
    (sparse_field hl _ he)).trans_eq (by ring))

def probeLimit (b : Box) (t : Finset Space) :=
  b.volume + t.card * (4*cloudConstant 0*b.volume)

theorem probeLimit_pos (b : Box) (t : Finset Space) : 0 < probeLimit b t := by
  have := b.vol_pos
  have := cloudConstant_pos 0
  unfold probeLimit
  positivity

theorem PathGrid.burden_cap (j : PathGrid b τ) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hl : 1 < b.side/2) (t : Finset Space) (z : Site) (r : j.Path) :
    j.burden t z r ≤ probeLimit b t := by
  have hp (X Y : Torus b.N) : probeChange b t z X Y ≤ t.card * (4*cloudConstant 0*b.volume) := by
    have he (U : Torus b.N) (v : Space) := (abs_sub (localOffset b z U v)
      (smoothPotential b U z)).trans (add_le_add (field_cap hl _ U) (field_cap hl z U))
    unfold probeChange
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun v _ ↦ (abs_sub ..).trans
      ((add_le_add (he X v) (he Y v)).trans_eq (by ring))
  unfold burden travelLoad probeLoad changes
  refine (sum_le_sum (s:=univ) (g:=fun k ↦ j.slice k * probeLimit b t)
    (fun k _ ↦ mul_le_mul_of_nonneg_left
      (add_le_add (density_cap b z (j.cloud r k.castSucc.succ))
        (hp (meshConfig (j.finish r)) (j.cloud r k.castSucc.succ))) (j.slice_nn hτ k))).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (probeLimit_pos ..).le (j.slice_total hτ ht)

end CoulombBEC
