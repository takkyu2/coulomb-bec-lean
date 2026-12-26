module

public import CoulombBEC.SharpField

/-!
# A ground-state kinetic identity against an arbitrary band-limited two-body drift
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {b : Box} {ψ : Amp b.N} {ℓ : ℝ} {p : Wave}

def velocityField (ℓ : ℝ) (a : Fin 3) (f : Amp N) := fun i ↦ momentum ℓ (i,a) f

theorem current_synth (ℓ : ℝ) (p : Wave) (f : Amp N) :
    current ℓ p f = energy ℓ p • densityMode p f +
      (2:ℝ) • ∑ a, ((p a : ℝ) * mesh ℓ) • synth (velocityField ℓ a f) p := by
  ext x
  simp only [Pi.add_apply,Pi.smul_apply]
  simp only [current_apply,velocity,twiceDot,Pi.smul_apply,smul_eq_mul,
    synth,velocityField,move,momentum,component,densityMode,Finset.sum_apply,
    ← sub_eq_add_neg,add_mul,sum_add_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [sum_mul]
  exact sum_congr rfl fun a _ ↦ by ring

theorem Ground.kinetic_cross (h : Ground b ψ) (p : Wave) :
    2 * (∑ a, ((p a:ℝ) * mesh b.side) *
      dot (densityMode p ψ) (synth (velocityField b.side a ψ) p)) =
    b.N * energy b.side p * (1 - structureFactor p ψ) := by
  have hd (a) := synth_domain (v := velocityField b.side a ψ)
    (fun i ↦ h.eigen.regular.momentum (i,a)) p
  have he := h.current_density p
  rw [current_synth,dot_add (h.1.density _) ((h.1.density _).scalar _)
    ((Domain.sum univ (fun a _ ↦ (hd a).scalar ((p a:ℝ)*mesh b.side))).scalar _),
    dot_mul,dot_self,dot_mul,dot_sum _ (h.1.density _) (fun a _ ↦ (hd a).scalar _)] at he
  simp only [dot_mul] at he
  rw [structureFactor]
  have hn := b.num_pos
  field_simp
  linarith only [he]

theorem Ground.gradient_cross (h : Ground b ψ) (t : Finset Wave) (c : Wave → ℝ) :
    2 * (∑ a, ∑ i, dot (momentum b.side (i,a) ψ) (taggedField t (waveD b.side a c) ψ i)) =
      b.N * ∑ p ∈ t, c p * energy b.side p * (1 - structureFactor p ψ) := by
  have he (a : Fin 3) := sample_adjoint (t := t) (u := modeField (waveD b.side a c) ψ)
    (v := velocityField b.side a ψ) (fun p _ ↦ (h.1.density p).scalar _)
    (fun i ↦ h.eigen.regular.momentum (i,a))
  change 2 * (∑ a, ∑ i, dot (velocityField b.side a ψ i)
    (onSites t (modeField (waveD b.side a c) ψ) i)) = _
  simp only [he,modeField,dot_swap (_ • _),dot_mul,waveD]
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [mul_assoc (c p),← mul_sum,dot_swap _ (densityMode p ψ)]
  rw [mul_left_comm,h.kinetic_cross]
  ring

def gradientCost (b : Box) (t : Finset Wave) (c : Wave → ℝ) (ψ : Amp b.N) :=
  ∑ a, ∑ i, mass (momentum b.side (i,a) ψ -
    (b.N:ℝ)⁻¹ • taggedField t (waveD b.side a c) ψ i)

theorem Ground.gradient_cost_eq (h : Ground b ψ) (t : Finset Wave) (c : Wave → ℝ) :
    gradientCost b t c ψ = kinetic b.side ψ -
      (∑ p ∈ t, c p * energy b.side p * (1 - structureFactor p ψ)) +
      (b.N:ℝ)⁻¹ ^ 2 * ∑ a, fieldPower t (waveD b.side a c) ψ := by
  have hh := mass_momentum h.eigen.regular
  rw [Fintype.sum_prod_type,sum_comm] at hh
  have hw := h.gradient_cross t c
  have hn := b.num_pos
  rw [gradientCost]
  simp only [fun a i ↦ mass_sub (h.eigen.regular.momentum (i,a))
    ((h.1.tagged t (waveD b.side a c) i).scalar (b.N:ℝ)⁻¹),dot_mul,mass_scale,
    sum_add_distrib,sum_sub_distrib,← mul_sum,hh,fieldPower]
  rw [mul_left_comm,hw,inv_mul_cancel_left₀ hn.ne']

end CoulombBEC
