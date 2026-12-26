module

public import CoulombBEC.TapDual

/-!
# Two weights on the same derivative, including the cost at the target
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J : Type} [Fintype I] [Fintype J] {P : J → J → ℝ}
    {a : I → ℝ} {r : I → J → ℝ} {f h g v : J → ℝ}
variable {a' : I → ℝ} {r' : I → J → ℝ} {B : ℝ}

theorem absorber_cost {u t F : J → ℝ} {C : ℝ}
    (hs : ∀ y z, P y z = P z y) (hn : ∀ y z, 0 ≤ P y z)
    (hv : absorber P u v = -F) (hg : ∀ y, 0 < g y)
    (ht : ∀ y, t y ≤ u y * g y + absorber P u g y)
    (hc : ∀ w : J → ℝ, -4 * ∑ y, F y * w y ≤ (∑ y, t y * w y^2) + C) :
    ∑ y, (u y * g y + absorber P u g y) * (v y / g y)^2 ≤ C := by
  have he := network_energy hs hn hg v u
  simp only [hv,Pi.neg_apply,neg_mul,sum_neg_distrib] at he
  have ha := sum_le_sum (s:=univ) fun y _ ↦
    mul_le_mul_of_nonneg_right (ht y) (sq_nonneg (v y / g y))
  linarith only [he,ha,hc (fun y ↦ v y / g y)]

theorem two_costs {t F : J → ℝ} {C : ℝ}
    (hs : ∀ y z, P y z = P z y) (hn : ∀ y z, 0 ≤ P y z)
    (hf : ∀ y, 0 ≤ f y) (ht : ∀ y, 0 ≤ t y)
    (hv : absorber P (f+t) v = -F) (hh : absorber P (f+t) h = f)
    (hg : ∀ y, 0 < h y ∧ h y < 1)
    (hc : ∀ w : J → ℝ, -4 * ∑ y, F y * w y ≤ (∑ y, t y * h y * w y^2) + C) :
    (∑ y, t y * (v y^2 / h y)) ≤ C ∧ (∑ y, f y * (v y^2 / (1-h y))) ≤ C := by
  have hp (y) := (hg y).1
  have hq (y) : 0 < (1-h) y := sub_pos.mpr (hg y).2
  have hs' : absorber P (f+t) (1-h) = t := by
    rw [absorber_complement,hh,add_sub_cancel_left]
  have ha (y) : t y * h y ≤ (f+t) y * h y + absorber P (f+t) h y := by
    rw [hh,Pi.add_apply]
    linarith only [hf y,mul_nonneg (hf y) (hp y).le]
  have hb (y) : t y * h y ≤ (f+t) y * (1-h) y + absorber P (f+t) (1-h) y := by
    rw [hs']
    exact (mul_le_of_le_one_right (ht y) (hg y).2.le).trans
      (le_add_of_nonneg_left (mul_nonneg (add_nonneg (hf y) (ht y)) (hq y).le))
  constructor
  · refine le_trans (sum_le_sum fun y _ ↦ ?_) (absorber_cost hs hn hv hp ha hc)
    rw [show t y * (v y^2/h y) = t y*h y*(v y/h y)^2 by
      have := hp y
      field_simp]
    exact mul_le_mul_of_nonneg_right (ha y) (sq_nonneg _)
  · refine le_trans (sum_le_sum fun y _ ↦ ?_) (absorber_cost hs hn hv hq hb hc)
    have hq' : 0 < 1 - h y := hq y
    rw [hs',show f y*(v y^2/(1-h y)) = f y*(1-h) y*(v y/(1-h) y)^2 by
      simp only [Pi.sub_apply,Pi.one_apply]
      field_simp]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [Pi.add_apply,add_mul]
    linarith only [ht y,mul_nonneg (ht y) (hq y).le]

theorem TapNet.costs [DecidableEq J] (n : TapNet P f a r)
    (he : h = nodeValue P f a r) (hp : 0 < B)
    (hb : ∀ i y, r i y ≠ 0 → tapValue r h i ≤ B * h y)
    (hv : absorber (P-tapMatrix a r) (f+intake a r) v = -tapForce a a' r r' h) :
    (∑ y, intake a r y * (v y^2 / h y)) ≤ 64 * B * tapWork a a' r r' h ∧
    (∑ y, f y * (v y^2 / (1-h y))) ≤ 64 * B * tapWork a a' r r' h := by
  subst h
  exact two_costs n.symmetric (fun y z ↦ (n.conducts.link y z).le) n.source
    (intake_nn a r) hv n.equation n.strict
    (tapWork_dual n.mass (fun y ↦ (n.strict y).1.le) (fun i ↦ (n.tap_bounds i).1) hp hb a a' r')

end CoulombBEC
