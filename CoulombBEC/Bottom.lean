module

public import CoulombBEC.Bilinear
public import CoulombBEC.ComplexState

/-!
# The bottom of the labelled Hamiltonian before imposing permutation symmetry
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

def allValues (b : Box) :=
  {e : ℝ | ∃ ψ : Amp b.N, Domain b.side ψ ∧ mass ψ = 1 ∧ form b.side ψ = e}

theorem allValues_nonempty (b : Box) : (allValues b).Nonempty :=
  ⟨0, flat b.N, flat_domain _ _, mass_flat _, flat_form _ _⟩

theorem all_bddBelow (b : Box) :
    BddBelow {e : ℝ | ∃ ψ : Amp b.N, Domain b.side ψ ∧ mass ψ = 1 ∧
      form b.side ψ = e} := by
  refine ⟨-lowerCost b.side b.N, ?_⟩
  rintro _ ⟨ψ, hd, hm, rfl⟩
  have h := coercive b.side_pos b.num_pos hd
  rw [hm] at h
  linarith [kinetic_nonneg b.side ψ]

theorem full_rayleigh (b : Box) (φ : Amp b.N) (hd : Domain b.side φ) :
    sInf (allValues b) * mass φ ≤ form b.side φ := by
  by_cases hφ : φ = 0
  · subst φ
    simp
  have hp := hd.mass_pos hφ
  let a := (Real.sqrt (mass φ))⁻¹
  have ha : a ^ 2 = (mass φ)⁻¹ := by rw [show a = _ from rfl, inv_pow, Real.sq_sqrt hp.le]
  have hm : mass (a • φ) = 1 := by rw [mass_scale, ha, inv_mul_cancel₀ hp.ne']
  have hmem : form b.side (a • φ) ∈ allValues b :=
    ⟨_, hd.scalar a, hm, rfl⟩
  have h := csInf_le (all_bddBelow b) hmem
  rw [form_scale, ha, inv_mul_eq_div] at h
  exact (le_div_iff₀ hp).mp h

/-- The unrestricted Fourier sector has a minimizer. -/
theorem full_exists (b : Box) : ∃ ψ : Amp b.N, Domain b.side ψ ∧ mass ψ = 1 ∧ Bottom b (form b.side ψ) := by
  obtain ⟨e, he, he', hm⟩ := exists_seq_tendsto_sInf (allValues_nonempty b) (all_bddBelow b)
  change ∀ n, ∃ ψ : Amp b.N, Domain b.side ψ ∧ mass ψ = 1 ∧
    form b.side ψ = e n at hm
  choose u hd hmass hform using hm
  let B := 2 * (e 0 + lowerCost b.side b.N)
  have hk (n : ℕ) : kinetic b.side (u n) ≤ B := by
    have h := coercive b.side_pos b.num_pos (hd n)
    rw [hmass n, hform n] at h
    unfold B
    linarith [he (Nat.zero_le n), kinetic_nonneg b.side (u n)]
  obtain ⟨f, σ, hσ, ht⟩ := point_subseq hd hmass
  have hn := mass_limit b.side_pos (fun n ↦ hd (σ n)) (fun n ↦ hmass (σ n))
    (fun n ↦ hk (σ n)) ht
  have hf := (kinetic_limit (fun n ↦ hd (σ n)) (fun n ↦ (hmass (σ n)).le)
    (fun n ↦ hk (σ n)) ht).1
  have hE : form b.side f ≤ sInf (allValues b) := by
    apply form_lsc b.side_pos (fun n ↦ hd (σ n)) (fun n ↦ (hmass (σ n)).le)
      (fun n ↦ hk (σ n)) ht
    simpa only [Function.comp_def, hform] using he'.comp hσ.tendsto_atTop
  exact ⟨f, hf, hn, fun φ hφ ↦
    (mul_le_mul_of_nonneg_right hE (mass_nonneg _)).trans (full_rayleigh b φ hφ)⟩

end CoulombBEC
