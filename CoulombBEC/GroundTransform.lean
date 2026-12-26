module

public import CoulombBEC.MomentumSum

/-!
# Ground-state transform on arbitrary trigonometric polynomial multipliers
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f : Amp N} {b : Box} {ψ : Amp b.N}

theorem component_sub (ℓ : ℝ) (x y : Config N) (a : Axis N) :
    component ℓ (x-y) a = component ℓ x a - component ℓ y a := by
  simp [component,sub_mul]

theorem free_polar (ℓ : ℝ) (x u v : Config N) :
    free ℓ (x-u) + free ℓ (x+v) - free ℓ x - free ℓ (x-(u-v)) =
    2 * ∑ a, component ℓ u a * component ℓ v a := by
  simp only [free_components,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [component_sub,component_add,component_sub,component_sub]
  ring

theorem grad_mirror (hr : reflect f = f) (ℓ : ℝ) (u v : Config N) :
    grad ℓ (move (-v) f) (move (-u) f) = grad ℓ (move u f) (move v f) := by
  have he (x) : f (-x) = f x := congrFun hr x
  rw [grad_swap,grad,grad,← tsum_neg]
  refine tsum_congr fun x ↦ ?_
  simp only [move,free_neg,← neg_add,he]

theorem Ground.move_form (h : Ground b ψ) (u v : Config b.N) :
    shiftForm b.side (form b.side ψ) (move u ψ) (move v ψ) =
      (∑ a, component b.side u a * component b.side v a) *
      dot (move u ψ) (move v ψ) := by
  have h1 := grad_move_sum h.1 h.1 u v
  have h2 := grad_move_sum h.1 h.1 (-v) (-u)
  have h3 := grad_move_sum h.1 h.1 0 (v-u)
  have h4 := grad_move_sum h.1 h.1 (u-v) 0
  simp only [sub_zero,zero_sub,neg_sub,sub_neg_eq_add,neg_add_eq_sub,move_zero,
    grad_mirror h.even] at h2 h3 h4
  have hd : HasSum (fun x ↦ ψ x * ψ (x + (v-u))) (dot ψ (move (v-u) ψ)) := by
    rw [dot_eq]
    exact (product_summable h.1.1 (h.1.move (v-u)).1).hasSum
  have he := ((h1.add h2).sub h3).sub h4
  have ht := hd.mul_left (2 * ∑ a, component b.side u a * component b.side v a)
  have hh := he.unique (ht.congr_fun fun x ↦ by
    linear_combination (ψ x * ψ (x+(v-u))) * free_polar b.side x u v)
  have hg := h.stationary (h.1.move (v-u))
  have hk := h.stationary (h.1.move (u-v))
  rw [shiftForm_swap] at hk
  simp only [shiftForm,interaction_move,dot_move] at hg hk ⊢
  rw [interaction_adjoint,dot_adjoint,neg_sub] at hk
  linarith only [hh,hg,hk]

variable {ι κ : Type*}

def probe (s : Finset ι) (u : ι → Config N) (c : ι → ℝ) (f : Amp N) :=
  ∑ i ∈ s, c i • move (u i) f

theorem Domain.probe (hf : Domain ℓ f) (s : Finset ι) (u : ι → Config N) (c : ι → ℝ) :
    Domain ℓ (CoulombBEC.probe s u c f) :=
  Domain.sum _ fun _ _ ↦ (hf.move _).scalar _

theorem probe_dot (hf : Domain ℓ f) (s : Finset ι) (t : Finset κ)
    (u : ι → Config N) (v : κ → Config N) (c : ι → ℝ) (d : κ → ℝ) :
    dot (probe s u c f) (probe t v d f) =
      ∑ i ∈ s, ∑ j ∈ t, c i * d j * dot (move (u i) f) (move (v j) f) := by
  change dot (probe s u c f) (∑ j ∈ t, d j • move (v j) f) = _
  rw [dot_sum _ (hf.probe s u c) (fun j _ ↦ (hf.move _).scalar _),sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [dot_mul,dot_swap,probe,dot_sum _ (hf.move _) (fun i _ ↦ (hf.move _).scalar _),mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [dot_mul,dot_swap]
  ring

theorem Ground.probe_form (h : Ground b ψ) (s : Finset ι) (u : ι → Config b.N) (c : ι → ℝ) :
    shiftForm b.side (form b.side ψ) (probe s u c ψ) (probe s u c ψ) =
    ∑ a, mass (probe s u (fun i ↦ c i * component b.side (u i) a) ψ) := by
  have hs := h.1.probe s u c
  unfold probe at hs ⊢
  rw [shiftForm_sum _ b.side_pos hs (fun i _ ↦ (h.1.move _).scalar _)]
  simp only [← dot_self, ← show ∀ c, probe s u c ψ = ∑ i ∈ s, c i • move (u i) ψ from
    fun _ ↦ rfl,probe_dot h.1]
  rw [sum_comm (f := fun a i ↦ ∑ j ∈ s,
    (c i * component b.side (u i) a) * (c j * component b.side (u j) a) *
      dot (move (u i) ψ) (move (u j) ψ))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [shiftForm_mul,shiftForm_swap,probe,shiftForm_sum _ b.side_pos (h.1.move _)
    (fun j _ ↦ (h.1.move _).scalar _),mul_sum,sum_comm (s := univ) (t := s)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [shiftForm_mul,h.move_form,sum_mul,mul_sum,mul_sum]
  exact sum_congr rfl fun a _ ↦ by ring

end CoulombBEC
