module

public import CoulombBEC.Clipping

/-!
# The strong eigen-equation against square-summable symmetric vectors
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ a : ℝ} {f g : Amp N}

theorem Regular.level_sum (hf : Regular ℓ f) (ha : 1 ≤ a) :
    Summable (fun x ↦ level ℓ a x ^ 2 * f x ^ 2) := by
  refine (Summable.mul_left (a ^ 2) hf).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun x ↦ ?_
  rw [← mul_assoc, ← mul_pow a]
  have he : level ℓ a x ≤ a * level ℓ 1 x := by
    unfold level
    nlinarith [free_nonneg ℓ x]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (level_pos ha _ _).le he 2) (sq_nonneg _)

theorem Regular.domain (hf : Regular ℓ f) : Domain ℓ f := by
  have hh := hf.level_sum le_rfl
  constructor
  · refine hh.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun x ↦ ?_
    have hx : 1 ≤ level ℓ 1 x := le_add_of_nonneg_right (free_nonneg _ _)
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hx)
  refine hh.of_nonneg_of_le (fun _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _)) fun x ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold level
  nlinarith [free_nonneg ℓ x]

def lap (ℓ : ℝ) (f : Amp N) : Amp N := fun x ↦ free ℓ x * f x

theorem Regular.lap (hf : Regular ℓ f) : Square (lap ℓ f) := by
  refine (hf.level_sum le_rfl).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun x ↦ ?_
  rw [CoulombBEC.lap, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (free_nonneg _ _)
    (le_add_of_nonneg_left zero_le_one) 2) (sq_nonneg _)

theorem grad_eq (ℓ : ℝ) (f g : Amp N) : grad ℓ f g = dot (lap ℓ f) g := by
  simp only [grad, dot_eq, lap, mul_assoc]

variable {b : Box} {ψ φ : Amp b.N} {E : ℝ}

theorem regular_covers (b : Box) (a : ℝ) (ψ φ : Amp b.N) :
    Covers b a (fun x ↦ level b.side a x ^ 2 * ψ x ^ 2 + φ x ^ 2) ψ φ := by
  intro x y
  left
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
    (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

theorem regular_summable (hψ : Regular b.side ψ) (hφ : Square φ) :
    Summable (fun q ↦ |green b.side q * pairs ψ φ q|) := by
  obtain ⟨a, δ, hr⟩ := small_rows_exist b
  have hs := (hψ.level_sum hr.shift).add hφ
  exact summable_of_sum_le (fun _ ↦ abs_nonneg _)
    (hr.bound_sum (fun _ ↦ by positivity) hs (regular_covers b a ψ φ) hψ.domain.square hφ)

theorem Regular.abs (hf : Regular ℓ f) : Regular ℓ (fun x ↦ |f x|) := by
  simpa only [Regular, sq_abs] using hf

theorem Square.abs (hg : Square g) : Square (fun x ↦ |g x|) := by
  simpa only [Square, sq_abs] using hg

/-- Approximating tests in the symmetric subspace by a free-energy cutoff. -/
def testCut (ℓ : ℝ) (n : ℕ) (f : Amp N) : Amp N :=
  fun x ↦ if free ℓ x ≤ n then f x else 0

theorem testCut_domain (hℓ : 0 < ℓ) (n : ℕ) (f : Amp N) : Domain ℓ (testCut ℓ n f) := by
  let s : Finset (Config N) := (free_sublevel_finite hℓ n).toFinset
  have hz (x) (hx : x ∉ s) : testCut ℓ n f x = 0 :=
    ite_eq_right (fun h ↦ hx ((Set.Finite.mem_toFinset _).mpr h))
  constructor <;> refine summable_of_ne_finset_zero (s := s) fun x hx ↦ ?_ <;> simp [hz x hx]

theorem Boson.testCut (hf : Boson f) (ℓ : ℝ) (n : ℕ) : Boson (testCut ℓ n f) := by
  intro σ x
  simp only [CoulombBEC.testCut, free_perm, hf σ x]

theorem testCut_limit (ℓ : ℝ) (f : Amp N) (x : Config N) :
    Tendsto (fun n ↦ testCut ℓ n f x) atTop (𝓝 (f x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (free ℓ x))] with n hn
  simp only [testCut, ite_eq_left hn]

theorem testCut_abs (ℓ : ℝ) (n : ℕ) (f : Amp N) (x : Config N) :
    |testCut ℓ n f x| ≤ |f x| := by
  unfold testCut
  split <;> simp

theorem dot_testCut (hf : Square f) (hg : Square g) (ℓ : ℝ) :
    Tendsto (fun n ↦ dot f (testCut ℓ n g)) atTop (𝓝 (dot f g)) := by
  simp_rw [dot_eq]
  refine tendsto_tsum_of_dominated_convergence (product_summable hf hg).abs
    (fun x ↦ (testCut_limit ℓ g x).const_mul _) (Eventually.of_forall fun n x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (testCut_abs _ _ _ _) (abs_nonneg _)

theorem corr_testCut (hf : Square f) (hg : Square g) (ℓ : ℝ) (v : Config N) :
    Tendsto (fun n ↦ corr f (testCut ℓ n g) v) atTop (𝓝 (corr f g v)) := by
  unfold corr
  refine tendsto_tsum_of_dominated_convergence (hf.corr_sum hg v).abs
    (fun x ↦ (testCut_limit ℓ g (x + v)).const_mul _) (Eventually.of_forall fun n x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (testCut_abs _ _ _ _) (abs_nonneg _)

theorem pairs_testCut (hf : Square f) (hg : Square g) (ℓ : ℝ) (q : Wave) :
    Tendsto (fun n ↦ pairs f (testCut ℓ n g) q) atTop (𝓝 (pairs f g q)) := by
  unfold pairs
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
  by_cases h : i = j
  · simp [h]
  simpa only [ite_eq_right h] using corr_testCut hf hg ℓ (transfer i j q)

theorem pairs_testCut_abs (hℓ : 0 < ℓ) (hf : Square f) (hg : Square g) (n : ℕ) (q : Wave) :
    |pairs f (testCut ℓ n g) q| ≤ pairs (fun x ↦ |f x|) (fun x ↦ |g x|) q := by
  unfold pairs
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_))
  split
  · simp
  refine (abs_tsum (hf.corr_sum (testCut_domain hℓ n g).square _)).trans ?_
  apply ((hf.corr_sum (testCut_domain hℓ n g).square _).abs).tsum_le_tsum _ (hf.abs.corr_sum hg.abs _)
  intro x
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (testCut_abs _ _ _ _) (abs_nonneg _)

theorem interaction_testCut (hψ : Regular b.side ψ) (hφ : Square φ) :
    Tendsto (fun n ↦ interaction (green b.side) ψ (testCut b.side n φ))
      atTop (𝓝 (interaction (green b.side) ψ φ)) := by
  unfold interaction
  refine Tendsto.div_const (tendsto_tsum_of_dominated_convergence
    (regular_summable hψ.abs hφ.abs)
    (fun q ↦ (pairs_testCut hψ.domain.square hφ b.side q).const_mul _)
    (Eventually.of_forall fun n q ↦ ?_)) _
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((pairs_testCut_abs b.side_pos hψ.domain.square hφ n q).trans (le_abs_self _)) (abs_nonneg _)

/-- Against an arbitrary L² test, the point Coulomb term is absolutely
convergent. This includes the second current applied to an eigenvector. -/
theorem Eigen.strong (h : Eigen b E ψ) (hφ : Square φ) (hb : Boson φ) :
    shiftForm b.side E ψ φ = 0 := by
  have ht := ((dot_testCut h.regular.lap hφ b.side).add
    (interaction_testCut h.regular hφ)).sub ((dot_testCut h.1.square hφ b.side).const_mul E)
  simp_rw [← grad_eq] at ht
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n ↦
    (h.2.2.2 _ (testCut_domain b.side_pos n φ) (hb.testCut _ _)).symm)

end CoulombBEC
