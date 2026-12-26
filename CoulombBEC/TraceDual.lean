module

public import CoulombBEC.SuperpositionLimit

/-!
# Dual trace inequality for fields with values in the many-body form domain
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ E : ℝ} {b : Box}
    {t : Finset Wave} {u : Wave → Amp N} {v : Fin N → Amp N}

theorem synth_domain (hv : ∀ i, Domain ℓ (v i)) (p : Wave) : Domain ℓ (synth v p) :=
  Domain.sum _ fun i _ ↦ (hv i).move _

theorem sample_domain (hu : ∀ p ∈ t, Domain ℓ (u p)) (i : Fin N) :
    Domain ℓ (onSites t u i) := Domain.sum _ fun p hp ↦ (hu p hp).move _

theorem sample_adjoint (hu : ∀ p ∈ t, Domain ℓ (u p)) (hv : ∀ i, Domain ℓ (v i)) :
    ∑ i, dot (v i) (onSites t u i) = ∑ p ∈ t, dot (u p) (synth v p) := by
  simp only [onSites,synth,fun i ↦ dot_sum t (hv i) (fun p hp ↦ (hu p hp).move (kick i p))]
  rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [dot_sum _ (hu p hp) (fun i _ ↦ (hv i).move _)]
  exact sum_congr rfl fun i _ ↦ by rw [dot_swap,dot_adjoint]

theorem weighted_dot_young {f g : Amp N} (hf : Domain ℓ f) (hg : Domain ℓ g)
    {w : ℝ} (hw : 0 < w) (r : ℝ) :
    2 * r * dot f g ≤ w * mass g + r^2 * (mass f/w) := by
  have hs := mass_nonneg (w • g - r • f)
  rw [mass_sub (hg.scalar _) (hf.scalar _),mass_scale,mass_scale,dot_mul,dot_swap,
    dot_mul] at hs
  rw [← mul_div_assoc,add_comm,← sub_le_iff_le_add,le_div_iff₀ hw]
  linarith only [hs]

def sampleLoad (ℓ : ℝ) (t : Finset Wave) (u : Wave → Amp N) :=
  ∑ p ∈ t, mass (u p) / profileW ℓ p

theorem Bottom.trace_dual (h : Bottom b E) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    {u : Wave → Amp b.N} {v : Fin b.N → Amp b.N}
    (hu : ∀ p ∈ t, Domain b.side (u p)) (hv : ∀ i, Domain b.side (v i)) (r : ℝ) :
    2 * r * (∑ i, dot (v i) (onSites t u i)) ≤
    (∑ i, (shiftForm b.side E (v i) (v i) + fieldConstant * mass (v i))) +
      16 * b.N * r^2 * sampleLoad b.side t u := by
  have hn := b.num_pos
  have hz := sum_le_sum (s := t) (fun p hp ↦ weighted_dot_young (hu p hp) (synth_domain hv p)
    (profileW_pos b.side p) (16*b.N*r))
  rw [← mul_sum,sum_add_distrib,← mul_sum ((t : Finset Wave))] at hz
  have hx := h.synth_partial hl hd hv t
  rw [sample_adjoint hu hv,sampleLoad]
  apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0:ℝ)<16) hn)).mp
  linarith only [hz,hx]

end CoulombBEC
