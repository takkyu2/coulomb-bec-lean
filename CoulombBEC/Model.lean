module

public import CoulombBEC.Shells
public import CoulombBEC.Units

/-!
# Canonical periodic Coulomb form

Fourier coefficients are real in this section. The complexification is the
orthogonal sum for real and imaginary coefficients. Momentum labels in each
coordinate range over the full integer lattice. In particular the form is
defined on the kinetic form domain, without a UV or particle occupation cutoff.
-/

@[expose] public section
noncomputable section

open Real Finset

namespace CoulombBEC

variable {N : ℕ}

@[simp] theorem kick_same (i : Fin N) (q : Wave) : kick i q i = q := Pi.single_eq_same _ _
@[simp] theorem kick_other {i j : Fin N} (h : i ≠ j) (q : Wave) : kick j q i = 0 :=
  Pi.single_eq_of_ne h _
@[simp] theorem kick_zero (i : Fin N) : kick i 0 = 0 := Pi.single_zero _
@[simp] theorem kick_neg (i : Fin N) (p : Wave) : kick i (-p) = -kick i p := Pi.single_neg _ _
theorem kick_add (i : Fin N) (p q : Wave) : kick i (p + q) = kick i p + kick i q :=
  Pi.single_add _ _ _

@[simp] theorem transfer_fst {i j : Fin N} (h : i ≠ j) (p : Wave) :
    transfer i j p i = p := by simp [transfer, h]
@[simp] theorem transfer_snd {i j : Fin N} (h : i ≠ j) (p : Wave) :
    transfer i j p j = -p := by simp [transfer, h.symm]
@[simp] theorem transfer_zero (i j : Fin N) : transfer i j 0 = 0 := by simp [transfer]
@[simp] theorem transfer_neg (i j : Fin N) (p : Wave) :
    transfer i j (-p) = -transfer i j p := by simp [transfer]; abel
@[simp] theorem transfer_same (i : Fin N) (p : Wave) : transfer i i p = 0 := by simp [transfer]
theorem transfer_ne {i j : Fin N} (h : i ≠ j) {p : Wave} (hp : p ≠ 0) :
    transfer i j p ≠ 0 := by
  intro he
  exact hp (by simpa [h] using congrFun he i)

theorem energy_components (ℓ : ℝ) (p : Wave) :
    energy ℓ p = ∑ a, ((p a : ℝ) * mesh ℓ) ^ 2 := by
  simp only [energy, radius, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, point_apply, sq_abs]

@[simp] theorem energy_neg (ℓ : ℝ) (p : Wave) : energy ℓ (-p) = energy ℓ p := by
  simp [energy_components]

theorem energy_para (ℓ : ℝ) (p q : Wave) :
    energy ℓ (p + q) + energy ℓ (p - q) = 2 * energy ℓ p + 2 * energy ℓ q := by
  simp only [energy_components, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.sub_apply,
    Int.cast_add, Int.cast_sub]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem free_nonneg (ℓ : ℝ) (x : Config N) : 0 ≤ free ℓ x :=
  sum_nonneg fun _ _ ↦ energy_nonneg _ _

@[simp] theorem free_zero (ℓ : ℝ) : free ℓ (0 : Config N) = 0 := by simp [free]
@[simp] theorem free_neg (ℓ : ℝ) (x : Config N) : free ℓ (-x) = free ℓ x := by simp [free]

theorem energy_le_free (ℓ : ℝ) (x : Config N) (i : Fin N) : energy ℓ (x i) ≤ free ℓ x :=
  single_le_sum (f := fun i ↦ energy ℓ (x i)) (fun _ _ ↦ energy_nonneg _ _) (mem_univ i)

theorem free_para (ℓ : ℝ) (x y : Config N) :
    free ℓ (x + y) + free ℓ (x - y) = 2 * free ℓ x + 2 * free ℓ y := by
  unfold free
  simp only [mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.sub_apply, energy_para]

theorem free_add_le (ℓ : ℝ) (x y : Config N) :
    free ℓ (x + y) ≤ 2 * free ℓ x + 2 * free ℓ y := by
  linarith [free_para ℓ x y, free_nonneg ℓ (x - y)]

theorem free_sub_le (ℓ : ℝ) (x y : Config N) :
    free ℓ (x - y) ≤ 2 * free ℓ x + 2 * free ℓ y := by
  linarith [free_para ℓ x y, free_nonneg ℓ (x + y)]

theorem mass_nonneg (ψ : Amp N) : 0 ≤ mass ψ := tsum_nonneg fun _ ↦ sq_nonneg _

theorem kinetic_nonneg (ℓ : ℝ) (ψ : Amp N) : 0 ≤ kinetic ℓ ψ :=
  tsum_nonneg fun _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _)

@[simp] theorem green_zero (ℓ : ℝ) : green ℓ 0 = 0 := by simp [green]
@[simp] theorem green_neg (ℓ : ℝ) (p : Wave) : green ℓ (-p) = green ℓ p := by simp [green]
theorem green_nonneg (ℓ : ℝ) (p : Wave) : 0 ≤ green ℓ p := one_div_nonneg.mpr (energy_nonneg _ _)

/-- Periodic Poisson equation in Fourier space, including the background. -/
theorem green_poisson {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Wave) :
    energy ℓ p * green ℓ p = 1 - if p = 0 then 1 else 0 := by
  by_cases hp : p = 0
  · simp [hp]
  simp [hp, green, (energy_pos hℓ hp).ne']

theorem energy_sublevel_finite {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℝ) :
    {k | energy ℓ k ≤ M}.Finite := by
  obtain ⟨m, hm⟩ := exists_nat_gt (√M / mesh ℓ)
  refine (Set.Finite.pi' (fun _ : Fin 3 ↦ Set.finite_Icc (-(m : ℤ)) m)).subset ?_
  intro k hk i
  have hm' := mesh_pos hℓ
  have h := point_coord (mesh ℓ) k i
  rw [abs_mul, abs_of_pos hm'] at h
  have hs : |(k i : ℝ)| < m := by
    apply lt_of_le_of_lt _ hm
    rw [le_div_iff₀ hm']
    exact h.trans (Real.le_sqrt_of_sq_le hk)
  have hz : |k i| ≤ (m : ℤ) := by exact_mod_cast hs.le
  exact abs_le.mp hz

theorem free_sublevel_finite {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℝ) :
    {x : Config N | free ℓ x ≤ M}.Finite := by
  refine (Set.Finite.pi' (fun _ : Fin N ↦ energy_sublevel_finite hℓ M)).subset ?_
  exact fun x hx i ↦ (energy_le_free ℓ x i).trans hx

end CoulombBEC
