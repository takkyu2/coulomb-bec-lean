module

public import CoulombBEC.Triple
public import CoulombBEC.CurrentError

/-!
# The empirical quadratic field tested against its current representation
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {b : Box} {ψ : Amp b.N} {f : Amp N}

theorem synth_tagged (t : Finset Wave) (c : Wave → ℝ) (f : Amp N) (q : Wave) :
    synth (taggedField t c f) q = ∑ p ∈ t, c p • densityMode (q-p) (densityMode p f) := by
  ext x
  simp only [synth,taggedField,onSites,modeField,move,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [densityMode,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show x + -kick i q + kick i p = x - kick i (q-p) by
    rw [sub_eq_add_neg q p,kick_add,kick_neg]
    abel]

theorem Ground.sample_current (h : Ground b ψ) (t : Finset Wave) (c : Wave → ℝ)
    (q : Wave) :
    dot (current b.side q ψ) (synth (taggedField t c ψ) q) =
    ∑ p ∈ t, c p * (twiceDot b.side q p / 2 * mass (densityMode (q-p) ψ) +
      twiceDot b.side q (q-p) / 2 * mass (densityMode p ψ)) := by
  rw [synth_tagged,dot_sum _ (h.eigen.regular.current _)
    (fun p _ ↦ ((h.1.density _).density _).scalar _)]
  exact sum_congr rfl fun p _ ↦ by rw [dot_mul,h.current_pair]

def cubicEntry (ℓ : ℝ) (c : Wave → ℝ) (f : Amp N) (q p : Wave) :=
  (c q / peak ℓ q) * c p *
    (twiceDot ℓ q p / 2 * mass (densityMode (q-p) f) +
      twiceDot ℓ q (q-p) / 2 * mass (densityMode p f))

def diffModes (ℓ : ℝ) (c : Wave → ℝ) (f : Amp N) (q : Wave) :=
  c q • currentDiff ℓ q f

theorem Ground.diff_domain (h : Ground b ψ) (c : Wave → ℝ) (q : Wave) :
    Domain b.side (diffModes b.side c ψ q) :=
  ((h.1.density q).sub ((h.eigen.regular.current _).scalar _)).scalar _

theorem Ground.cubic_eq (h : Ground b ψ) (t : Finset Wave) (c : Wave → ℝ) :
    fieldPower t c ψ = (∑ q ∈ t, ∑ p ∈ t, cubicEntry b.side c ψ q p) +
      ∑ i, dot (taggedField t c ψ i) (onSites t (diffModes b.side c ψ) i) := by
  have ht := h.1.tagged t c
  have he := sample_adjoint (t := t) (u := modeField c ψ)
    (fun q _ ↦ (h.1.density _).scalar _) ht
  change (∑ i, dot (taggedField t c ψ i) (taggedField t c ψ i)) = _ at he
  simp only [dot_self] at he
  rw [fieldPower,he,sample_adjoint (fun q _ ↦ h.diff_domain c q) ht,← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [modeField,diffModes,currentDiff,dot_swap,dot_mul,dot_swap (c q • _),dot_mul,
    dot_sub (synth_domain ht _) (h.1.density _) ((h.eigen.regular.current _).scalar _),
    dot_mul,dot_swap _ (current _ _ _),h.sample_current]
  simp only [cubicEntry,mul_assoc (c q / _),← mul_sum]
  ring

end CoulombBEC
