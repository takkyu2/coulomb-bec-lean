module

public import CoulombBEC.CenterKernel
public import CoulombBEC.CloudApproximation

/-!
# Decay away from the center, including the constant from the neutralizing background
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {R : ℝ}

def sourcePrice := 16*(cloudConstant 0 + offsetSize + |profileSup smearProfile|)

theorem sourcePrice_pos : 0 < sourcePrice := by
  have := cloudConstant_pos 0
  have := offsetSize_pos
  unfold sourcePrice
  positivity

theorem neutral_price (b : Box) (hr : 0 < R) (hs : R < b.side/2) :
    R * |neutralMass R / b.volume| ≤ |profileSup smearProfile| := by
  have hp : R ≤ b.side := by linarith only [hr,hs]
  rw [abs_of_pos (div_pos (neutralMass_pos hr) b.vol_pos),← mul_div_assoc,
    div_le_iff₀ b.vol_pos]
  have hb := (neutralMass_bound hr).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) zero_le_two)
  have hv := pow_le_pow_left₀ hr.le hp 3
  unfold Box.volume
  linarith only [mul_le_mul_of_nonneg_left hb hr.le,
    mul_le_mul_of_nonneg_left hv (abs_nonneg (profileSup smearProfile)),
    mul_nonneg (abs_nonneg (profileSup smearProfile)) (pow_pos hr 3).le]

theorem center_decay (hl : 1 < b.side/2) (x : Site) :
    |centerKernel b x| ≤ sourcePrice / (1 + siteRadius b.side x) := by
  have hn := radius_nn b.side_pos x
  have h₀ := cloudConstant_pos 0
  have h₁ := offsetSize_pos
  rw [le_div_iff₀ (by positivity)]
  unfold sourcePrice
  rcases le_or_gt (1 + siteRadius b.side x) 16 with hx|hx
  · linarith only [mul_le_mul (center_bounds hl x) hx (by positivity) (by positivity),
      abs_nonneg (profileSup smearProfile)]
  let R := (1+siteRadius b.side x)/4
  have hr : 0 < R := by unfold R; positivity
  have hs : R < b.side/2 := by unfold R; linarith only [hl,radius_diameter b.side_pos x]
  have hm := broadSignal_exact hl hr hs x (by unfold R; linarith only [hx])
  have ht := (broadSignal_band hl hr hs).bound b.side_pos hr x
  simp only [zero_add,pow_one,one_mul,le_div_iff₀ hr] at ht
  have hu := neutral_price b hr hs
  have hv : R * |fullOffset b| ≤ offsetSize := by
    change R * |offsetSize / b.volume| ≤ _
    rw [abs_of_pos (div_pos h₁ b.vol_pos),← mul_div_assoc,div_le_iff₀ b.vol_pos]
    have hv' : R ≤ b.volume := by
      unfold Box.volume
      exact le_trans (by linarith only [hl,hs] : R ≤ b.side)
        (le_self_pow₀ (by linarith only [hl]) (by decide))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hv' h₁.le
  have he : centerKernel b x = broadSignal b.side R x - neutralMass R / b.volume -
      fullOffset b := by rw [hm,add_sub_cancel_right]; rfl
  have hc := (abs_sub (broadSignal b.side R x - neutralMass R / b.volume)
    (fullOffset b)).trans (add_le_add (abs_sub _ _) le_rfl)
  rw [← he] at hc
  rw [show 1+siteRadius b.side x = 4*R by unfold R; ring]
  linarith only [mul_le_mul_of_nonneg_left hc hr.le,ht,hu,hv,h₀,h₁,
    abs_nonneg (profileSup smearProfile)]

end CoulombBEC
