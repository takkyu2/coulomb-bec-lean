module

public import CoulombBEC.ProbeSlice

/-!
# An induction step for labelled marginals at arbitrary reciprocal-space centers
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ι : Type} {b : Box} {ψ : Amp b.N} {I : Finset (Fin b.N)} {k : Fin b.N}
    {s : Finset ι} {u : ι → Config b.N} {C M : ℝ}

def DensityCap {N : ℕ} (f : Amp N) (I : Finset (Fin N)) (C : ℝ) :=
  ∀ {ι : Type} (s : Finset ι) (u : ι → Config N), Set.InjOn u ↑s →
    (∀ i ∈ s, carried I (u i)) → ∀ c, mass (probe s u c f) ≤ C * ∑ i ∈ s, c i^2

theorem DensityCap.slice (hc : DensityCap ψ I C) (hi : Set.InjOn u ↑s)
    (hu : ∀ i ∈ s, carried (insert k I) (u i)) (c : ι → ℝ) :
    sampleLoad b.side (coordSet s u k) (sliceProbe s u c ψ k) ≤
      C * ∑ i ∈ s, c i^2 * packetWeight b.side (u i k) := by
  rw [sampleLoad,← sum_coord s u k (fun q i ↦ c i^2 * packetWeight b.side q),mul_sum]
  refine sum_le_sum fun q _ ↦ ?_
  rw [← sum_mul,← mul_assoc]
  rw [packetWeight,profileW,weight,div_pow,one_pow,one_div,div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (hc _ _ (slice_inj hi k q) (slice_carried hu q) c) (sq_nonneg _)

theorem Ground.slice_bound (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hk : k ∉ I) (hc : DensityCap ψ I C) (hi : Set.InjOn u ↑s)
    (hu : ∀ i ∈ s, carried (insert k I) (u i)) (r : ℝ) (c : ι → ℝ) :
    (2*r-fieldConstant) * mass (probe s u c ψ) ≤
      shiftForm b.side (form b.side ψ) (probe s u c ψ) (probe s u c ψ) +
        16 * ((I.card:ℝ)+1) * r^2 * C *
          ∑ i ∈ s, c i^2 * packetWeight b.side (u i k) := by
  have he := h.bottom.trace_omit hl hd
    (t := coordSet s u k) (u := sliceProbe s u c ψ k)
    (fun _ _ ↦ h.1.probe _ _ _) I hk (sliced_symmetry hk hu h.2.1 c) r
  rw [assemble_probe] at he
  rw [mul_assoc _ C]
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hc.slice (b := b) hi hu c) (by positivity)))

def ProbeCap {N : ℕ} (ψ : Amp N) {ι : Type} (s : Finset ι)
    (u : ι → Config N) (M : ℝ) :=
  ∀ c, mass (probe s u c ψ) ≤ M * ∑ i ∈ s, c i^2

theorem probe_shift {N : ℕ} (s : Finset ι) (u : ι → Config N) (f : Amp N)
    (v : Config N) (c : ι → ℝ) :
    probe s (fun i ↦ u i - v) c f = move (-v) (probe s u c f) := by
  ext x
  simp only [probe,move,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ ↦ by rw [sub_eq_add_neg,add_comm (u i),add_assoc]

theorem ProbeCap.shifted (hc : ProbeCap ψ s u M) (v : Config b.N) :
    ProbeCap ψ s (fun i ↦ u i - v) M := by
  intro c
  rw [probe_shift,move_mass]
  exact hc c

theorem ProbeCap.form_bound (hm : ProbeCap ψ s u M) (h : Ground b ψ)
    (c : ι → ℝ) :
    shiftForm b.side (form b.side ψ) (probe s u c ψ) (probe s u c ψ) ≤
      M * ∑ i ∈ s, c i^2 * free b.side (u i) := by
  rw [h.probe_form]
  refine (sum_le_sum (s := univ) fun a (_ : a ∈ (univ : Finset (Axis b.N))) ↦
    hm (fun i ↦ c i * component b.side (u i) a)).trans_eq ?_
  rw [← mul_sum,sum_comm]
  simp only [free_components,mul_pow,mul_sum]

theorem packetSum_one (ℓ : ℝ) (I : Finset (Fin b.N)) (v : Config b.N) (hk : k ∈ I) :
    packetWeight ℓ (v k) ≤ packetSum ℓ I v :=
  single_le_sum (f := fun j ↦ packetWeight ℓ (v j)) (fun _ _ ↦ sq_nonneg _) hk

theorem packetSum_free {N : ℕ} (ℓ : ℝ) (I : Finset (Fin N)) (v : Config N)
    (hv : carried I v) : free ℓ v ≤ packetSum ℓ I v := by
  rw [← hv.energy,subsetEnergy,packetSum]
  refine sum_le_sum fun i _ ↦ ?_
  unfold packetWeight
  nlinarith [energy_nonneg ℓ (v i)]

end CoulombBEC
