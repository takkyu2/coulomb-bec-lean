module

public import CoulombBEC.Occupation
public import CoulombBEC.Point

/-!
# Pair subtraction and the flat canonical trial vector

The density square identity is an absolutely convergent identity on the full
momentum space. The self pairs are subtracted before summing over momenta.
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {ψ φ : Amp N}

theorem overlap_shift (ψ φ : Amp N) (u v : Config N) :
    (∑' x, ψ (x - u) * φ (x - v)) = corr ψ φ (u - v) := by
  rw [← tsum_shift (fun x ↦ ψ (x - u) * φ (x - v)) u, corr]
  exact tsum_congr fun x ↦ by rw [add_sub_cancel_right, add_sub_assoc]

theorem density_square (hψ : Domain ℓ ψ) (p : Wave) :
    mass (densityMode p ψ) = ∑ i : Fin N, ∑ j : Fin N, corr ψ ψ (transfer i j p) := by
  let g := fun (i j : Fin N) (x : Config N) ↦ ψ (x - kick i p) * ψ (x - kick j p)
  have hs (i j : Fin N) : Summable (g i j) := by
    simp only [g, sub_eq_add_neg]
    exact product_summable (shift_series hψ.1 _) (shift_series hψ.1 _)
  have ha (i : Fin N) : Summable fun x ↦ ∑ j, g i j x :=
    summable_sum fun j _ ↦ hs i j
  calc
    _ = ∑' x, ∑ i, ∑ j, g i j x := by
      refine tsum_congr fun x ↦ ?_
      simp only [densityMode, sq, sum_mul, mul_sum, g]
      exact sum_comm
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun i _ ↦ ha i)]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Summable.tsum_finsetSum (fun j _ ↦ hs i j)]
      exact sum_congr rfl fun j _ ↦ overlap_shift ψ ψ _ _

theorem pairs_eq (hψ : Domain ℓ ψ) (p : Wave) :
    pairs ψ ψ p = mass (densityMode p ψ) - N * mass ψ := by
  rw [eq_sub_iff_add_eq, density_square hψ p]
  have hn : (N : ℝ) * mass ψ = ∑ _i : Fin N, mass ψ := by simp
  rw [hn, pairs, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hd : mass ψ = ∑ j : Fin N, if i = j then mass ψ else 0 := by simp
  rw [hd, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by
    by_cases h : i = j <;> simp [h, corr_self_zero]

theorem structure_nonneg (p : Wave) (ψ : Amp N) : 0 ≤ structureFactor p ψ :=
  div_nonneg (mass_nonneg _) (Nat.cast_nonneg _)

theorem structure_identity (hψ : Domain ℓ ψ) (hN : 0 < (N : ℝ)) (hn : mass ψ = 1)
    (p : Wave) :
    pairs ψ ψ p = N * (structureFactor p ψ - 1) := by
  rw [pairs_eq hψ, structureFactor, hn]
  field_simp

theorem coulomb_identity (hℓ : 0 < ℓ) (hψ : Domain ℓ ψ) (hN : 0 < (N : ℝ))
    (hn : mass ψ = 1) :
    Summable (fun p ↦ |(structureFactor p ψ - 1) / energy ℓ p|) ∧
      interaction (green ℓ) ψ ψ = (∑' p, (structureFactor p ψ - 1) / energy ℓ p) / 4 := by
  have he (p : Wave) : (structureFactor p ψ - 1) / energy ℓ p =
      green ℓ p * pairs ψ ψ p / N := by
    rw [green, structure_identity hψ hN hn]
    field_simp
  simp_rw [he]
  refine ⟨((interaction_summable hℓ hψ hψ (abs_green_le _)).div_const _).abs, ?_⟩
  rw [interaction, tsum_div_const]
  ring

theorem pairs_lower (hψ : Domain ℓ ψ) (p : Wave) :
    -(N * mass ψ) ≤ pairs ψ ψ p := by
  rw [pairs_eq hψ p]
  linarith [mass_nonneg (densityMode p ψ)]

theorem flat_domain (ℓ : ℝ) (N : ℕ) : Domain ℓ (flat N) := by
  constructor <;> refine summable_of_ne_finset_zero (s := {0}) fun x hx ↦ ?_ <;>
    simp [flat, show x ≠ 0 by simpa using hx]

theorem flat_boson (N : ℕ) : Boson (flat N) := by
  intro σ x
  have he : x ∘ σ = 0 ↔ x = 0 := by
    constructor
    · intro h
      funext i
      simpa using congrFun h (σ.symm i)
    · rintro rfl; rfl
  simp [flat, he]

@[simp] theorem mass_flat (N : ℕ) : mass (flat N) = 1 := by
  rw [mass, tsum_eq_single 0]
  · simp [flat]
  exact fun x hx ↦ by simp [flat, hx]

@[simp] theorem kinetic_flat (ℓ : ℝ) (N : ℕ) : kinetic ℓ (flat N) = 0 := by
  rw [kinetic, tsum_eq_single 0]
  · simp [flat]
  exact fun x hx ↦ by simp [flat, hx]

theorem corr_flat (v : Config N) (h : v ≠ 0) : corr (flat N) (flat N) v = 0 := by
  rw [corr, tsum_eq_single 0]
  · simp [flat, h]
  exact fun x hx ↦ by simp [flat, hx]

theorem flat_form (ℓ : ℝ) (N : ℕ) : form ℓ (flat N) = 0 := by
  rw [form, kinetic_flat, zero_add, interaction]
  have he (p : Wave) : green ℓ p * pairs (flat N) (flat N) p = 0 := by
    by_cases hp : p = 0
    · simp [hp]
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    split
    · rfl
    next hij => exact corr_flat _ (transfer_ne hij hp)
  simp [he]

theorem ground_energy_nonpos {b : Box} {f : Amp b.N} (h : Ground b f) :
    form b.side f ≤ 0 := by
  simpa only [mass_flat, mul_one, flat_form] using
    h.2.2.2 (flat b.N) (flat_domain _ _) (flat_boson _)

end CoulombBEC
