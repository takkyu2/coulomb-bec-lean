module

public import CoulombBEC.Radial
public import CoulombBEC.Slab

/-!
# The reciprocal lattice and its cubes

We partition momentum space using half-open cubes. The constant mode is the
single cube indexed by 0. Its value is set to zero before taking a limit.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set Topology

namespace CoulombBEC

def index (a : ℝ) (x : Space) : Wave := fun i ↦ ⌊x i / a⌋

def cube (a : ℝ) (k : Wave) := {x | index a x = k}

def sample (a : ℝ) (F : ℝ → ℝ) (x : Space) := F ‖point a (index a x)‖

variable {a ℓ : ℝ}

theorem mesh_pos (hℓ : 0 < ℓ) : 0 < mesh ℓ := by unfold mesh; positivity

theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

@[simp] theorem point_apply (a : ℝ) (k : Wave) (i : Fin 3) :
    point a k i = k i * a := rfl

@[simp] theorem point_zero (a : ℝ) : point a 0 = 0 := by ext; simp
@[simp] theorem radius_zero (ℓ : ℝ) : radius ℓ 0 = 0 := by simp [radius]
@[simp] theorem energy_zero (ℓ : ℝ) : energy ℓ 0 = 0 := by simp [energy]
@[simp] theorem reference_zero (ℓ : ℝ) : reference ℓ 0 = 0 := by simp [reference]

theorem point_coord (a : ℝ) (k : Wave) (i : Fin 3) :
    |(k i : ℝ) * a| ≤ ‖point a k‖ := by
  simpa only [point_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (point a k) i

theorem mesh_le_norm (ha : 0 < a) {k : Wave} (hk : k ≠ 0) : a ≤ ‖point a k‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  apply le_trans _ (point_coord a k i)
  rw [abs_mul, abs_of_pos ha]
  exact le_mul_of_one_le_left ha.le h1

theorem radius_pos (hℓ : 0 < ℓ) {k : Wave} (hk : k ≠ 0) : 0 < radius ℓ k :=
  (mesh_pos hℓ).trans_le (mesh_le_norm (mesh_pos hℓ) hk)

theorem energy_pos (hℓ : 0 < ℓ) {k : Wave} (hk : k ≠ 0) : 0 < energy ℓ k :=
  pow_pos (radius_pos hℓ hk) _

theorem measurable_index (a : ℝ) : Measurable (index a) := by
  refine Measurable.of_eval fun i ↦ Measurable.floor ?_
  fun_prop

theorem sample_measurable (a : ℝ) (F : ℝ → ℝ) : Measurable (sample a F) :=
  (measurable_of_countable (fun k ↦ F ‖point a k‖)).comp (measurable_index a)

theorem measurable_cube (a : ℝ) (k : Wave) : MeasurableSet (cube a k) :=
  (measurable_index a) (measurableSet_singleton k)

theorem cube_interval (ha : 0 < a) {x : Space} {k : Wave} :
    x ∈ cube a k ↔ ∀ i, (k i : ℝ) * a ≤ x i ∧ x i < (k i + 1 : ℝ) * a := by
  change index a x = k ↔ _
  rw [funext_iff]
  simp only [index, Int.floor_eq_iff, le_div_iff₀ ha, div_lt_iff₀ ha]

theorem cube_volume (ha : 0 < a) (k : Wave) : volume.real (cube a k) = a ^ 3 := by
  let sides := fun i ↦ Ico ((k i : ℝ) * a) ((k i + 1 : ℝ) * a)
  have hm : MeasurableSet (Set.univ.pi sides) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ico
  have he : cube a k = (WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹' (Set.univ.pi sides) := by
    ext x
    rw [cube_interval ha, mem_preimage, mem_univ_pi]
    rfl
  rw [Measure.real, he, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    hm.nullMeasurableSet, volume_pi_pi, ENNReal.toReal_prod]
  simp [sides, Real.volume_Ico, add_mul, ENNReal.toReal_ofReal ha.le]

theorem cube_distance (ha : 0 < a) (x : Space) :
    ‖x - point a (index a x)‖ ≤ 2 * a := by
  have hc := (cube_interval ha (x := x) (k := index a x)).mp rfl
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, a ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖x i - (index a x i : ℝ) * a‖ ^ 2 ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hc i).1)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (hc i).1) (by linarith [(hc i).2]) 2
    _ ≤ _ := by simp; nlinarith [sq_nonneg a]

theorem cube_norm (ha : 0 < a) {x : Space} (hk : index a x ≠ 0) :
    ‖x‖ ≤ 3 * ‖point a (index a x)‖ := by
  linarith [norm_sub_norm_le x (point a (index a x)), cube_distance ha x, mesh_le_norm ha hk]

theorem cube_approx (x : Space) :
    Tendsto (fun ℓ ↦ ‖point (mesh ℓ) (index (mesh ℓ) x)‖) atTop (𝓝 ‖x‖) := by
  have hm : Tendsto (fun ℓ ↦ 2 * mesh ℓ) atTop (𝓝 0) := by
    simpa using mesh_tendsto.const_mul 2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun _ ↦ norm_nonneg _) ?_ hm)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact (abs_norm_sub_norm_le _ _).trans (cube_distance (mesh_pos hℓ) x)

theorem cube_hasSum (ha : 0 < a) {F : ℝ → ℝ} (hi : Integrable (sample a F) volume) :
    HasSum (fun k : Wave ↦ a ^ 3 * F ‖point a k‖) (∫ x : Space, sample a F x) := by
  have hd : Pairwise (Function.onFun Disjoint (cube a)) := by
    intro j k hjk
    exact disjoint_left.mpr fun _ hj hk ↦ hjk (Eq.trans (Eq.symm hj) hk)
  have hu : (⋃ k, cube a k) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨index a x, rfl⟩
  have h := hasSum_integral_iUnion (measurable_cube a) hd (hi.integrableOn (s := ⋃ k, cube a k))
  rw [hu, setIntegral_univ] at h
  convert h using 1
  ext k
  symm
  calc
    _ = ∫ _x in cube a k, F ‖point a k‖ := by
      refine setIntegral_congr_fun (measurable_cube a k) fun x hx ↦ ?_
      unfold sample
      rw [show index a x = k from hx]
    _ = _ := by rw [setIntegral_const, cube_volume ha, smul_eq_mul]

end CoulombBEC
