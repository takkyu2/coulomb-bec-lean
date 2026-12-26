module

public import CoulombBEC.PacketTrial
public import CoulombBEC.CoreLimit

/-!
# A volume-independent one-particle kinetic form inequality at the spectral bottom
-/

@[expose] public section
noncomputable section
open Filter Finset Topology

namespace CoulombBEC

variable {b : Box} {E : ℝ} {f ψ : Amp b.N}

theorem Bottom.label_core (h : Bottom b E) (hl : 1 ≤ b.side) {s : Finset (Config b.N)}
    (hf : OnCore s f) (k : Fin b.N) :
    labelKinetic b.side k f ≤ form b.side f - E * mass f + (packetCost + 1/2) * mass f := by
  have hℓ := b.side_pos
  let g := measured b.side 1 k f
  obtain ⟨K,hk,hK⟩ := hf.trial_average hl k
  have hv := hf.interaction_sum hℓ one_pos k
  have hm := (hf.mass_average hℓ k).mul_left E
  have hu (c : Wave) : E * mass (g c) ≤ trialEnergy s b.side k f c +
      interaction (green b.side) (g c) (g c) := by
    have hg : OnCore s (g c) := hf.measured b.side 1 k c
    have hh := h.boost (hg.domain _) (kick k (recenter c))
    rw [tsum_eq_sum (s := s) (fun x hx ↦ by simp [hg x hx])] at hh
    exact hh
  have he := hm.summable.tsum_le_tsum hu (hk.add hv).summable
  rw [hm.tsum_eq,(hk.add hv).tsum_eq] at he
  have hz := partitionZ_pos hℓ one_pos
  have ha := mul_le_mul_of_nonneg_left (hf.measured_le hℓ zero_le_one k) hz.le
  apply (mul_le_mul_iff_right₀ hz).mp
  unfold form
  linarith only [he,hK,ha]

/-- A form inequality on all labelled H¹ tests. No permutation symmetry
or cutoff on the test vector is required. -/
theorem Bottom.label (h : Bottom b E) (hl : 1 ≤ b.side) (hf : Domain b.side f) (k : Fin b.N) :
    labelKinetic b.side k f ≤ form b.side f - E * mass f + (packetCost + 1/2) * mass f := by
  have hm := core_mass hf
  have ht := ((core_form_limit b.side_pos hf).sub (hm.const_mul E)).add
    (hm.const_mul (packetCost + 1/2))
  exact le_of_tendsto_of_tendsto (core_squares b.side f (hf.label_kinetic k).summable) ht
    (Eventually.of_forall fun n ↦ h.label_core hl (testCut_core b.side_pos f n) k)

theorem Ground.label_bound (h : Ground b ψ) (hl : 1 ≤ b.side) (hf : Domain b.side f) (k : Fin b.N) :
    labelKinetic b.side k f ≤ shiftForm b.side (form b.side ψ) f f + (packetCost + 1/2) * mass f := by
  rw [shiftForm_diag]
  exact h.bottom.label hl hf k

end CoulombBEC
