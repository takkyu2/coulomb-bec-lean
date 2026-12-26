module

public import CoulombBEC.Characteristic

/-!
# Energy comparison of a translated momentum against a modulated screened field
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {η P : ℝ}

def kineticSignal (b : Box) (t : Finset Wave) (c : Wave → ℝ) (ψ : Amp b.N) (r : Site) :=
  ∑ p ∈ t, cosinePart r c p * energy b.side p * (1 - structureFactor p ψ)

theorem dyad_dot {N : ℕ} {f g : Amp N} {ℓ : ℝ} (hf : Domain ℓ f) (hg : Domain ℓ g)
    (hη : 0 < η) :
    |2 * dot f g| ≤ η * mass f + mass g / η := by
  have h1 := weighted_dot_young hg hf hη 1
  have h2 := weighted_dot_young hg hf hη (-1)
  rw [dot_swap]
  apply abs_le.mpr
  constructor <;> linarith only [h1,h2]

theorem Ground.modulated_signal (h : Ground b ψ) (t : Finset Wave) (c : Wave → ℝ)
    (hη : 0 < η) (r : Site) :
    |2 * kineticCos b.side ψ r - kineticSignal b t c ψ r| ≤
      η * kinetic b.side ψ + modulatedCost b t c ψ r / η := by
  have hv := h.eigen.regular
  let A := fun a i ↦ momentum b.side (i,a) ψ
  let B := fun a i ↦ taggedField t (waveD b.side a (cosinePart r c)) ψ i
  let C := fun a i ↦ cosineShift r i (A a i) - (b.N:ℝ)⁻¹ • B a i
  have hs : (∑ a, ∑ i, 2 * dot (A a i) (C a i)) =
      2 * kineticCos b.side ψ r - kineticSignal b t c ψ r := by
    have ht := h.gradient_cross t (cosinePart r c)
    simp only [A,B,C,dot_sub (hv.momentum _) ((hv.momentum _).cosine r _)
      ((h.1.tagged t _ _).scalar _),dot_mul,← mul_sum,sum_sub_distrib]
    rw [mul_sub,mul_left_comm 2 (b.N:ℝ)⁻¹,ht,inv_mul_cancel_left₀ b.num_pos.ne']
    rfl
  have hm := mass_momentum hv
  rw [Fintype.sum_prod_type,sum_comm] at hm
  rw [← hs,← hm,modulatedCost,mul_sum,sum_div,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
  rw [mul_sum,sum_div,← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ dyad_dot (hv.momentum (i,a))
    (((hv.momentum (i,a)).cosine r i).sub ((h.1.tagged t _ i).scalar _)) hη)

end CoulombBEC
