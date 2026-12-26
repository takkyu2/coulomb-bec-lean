module

public import CoulombBEC.Scale

/-!
# Power bounds uniform in the density and in every scaled length
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

/-- Split density, cutoff and probe into two independent scales.
The support of the cutoff is proportional to 1/(s v). In the application
v is the greater of 1 and the physical wave number. -/
structure Probe where
  d : ℝ
  s : ℝ
  v : ℝ
  t : ℝ
  hs : 1 ≤ s
  hv : 1 ≤ v
  hd : s^7 ≤ d
  ht : 0 ≤ t
  band : t ≤ v^2

namespace Probe

theorem sp (x : Probe) : 0 < x.s := zero_lt_one.trans_le x.hs
theorem vp (x : Probe) : 0 < x.v := zero_lt_one.trans_le x.hv
theorem dp (x : Probe) : 0 < x.d := (pow_pos x.sp _).trans_le x.hd

end Probe

/-- A constant independent of both scales and the density. -/
def Grows (f : Probe → ℝ) (m n : ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Probe, |f x| ≤ C * x.s^m * x.v^n

namespace Grows
variable {f g : Probe → ℝ} {m n i j : ℤ}

theorem const (c : ℝ) : Grows (fun _ ↦ c) 0 0 :=
  ⟨|c|,abs_nonneg _,fun _ ↦ by simp⟩

theorem variable_s : Grows (fun x ↦ x.s) 1 0 :=
  ⟨1,zero_le_one,fun x ↦ by simp [abs_of_pos x.sp]⟩

theorem variable_v : Grows (fun x ↦ x.v) 0 1 :=
  ⟨1,zero_le_one,fun x ↦ by simp [abs_of_pos x.vp]⟩

theorem variable_t : Grows (fun x ↦ x.t) 0 2 :=
  ⟨1,zero_le_one,fun x ↦ by simpa [abs_of_nonneg x.ht] using x.band⟩

theorem sqrt_t : Grows (fun x ↦ Real.sqrt x.t) 0 1 :=
  ⟨1,zero_le_one,fun x ↦ by
    simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using (Real.sqrt_le_iff.mpr ⟨x.vp.le,x.band⟩)⟩

theorem inv_s : Grows (fun x ↦ x.s⁻¹) (-1) 0 :=
  ⟨1,zero_le_one,fun x ↦ by simp [abs_of_pos x.sp]⟩

theorem inv_v : Grows (fun x ↦ x.v⁻¹) 0 (-1) :=
  ⟨1,zero_le_one,fun x ↦ by simp [abs_of_pos x.vp]⟩

theorem inv_d : Grows (fun x ↦ x.d⁻¹) (-7) 0 := by
  refine ⟨1,zero_le_one,fun x ↦ ?_⟩
  simpa [abs_of_pos x.dp,zpow_neg] using
    (one_div_le_one_div_of_le (pow_pos x.sp _) x.hd)

theorem relax (hf : Grows f m n) (hs : m ≤ i) (hv : n ≤ j) : Grows f i j := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,fun x ↦ (hf x).trans ?_⟩
  have := x.sp
  have := x.vp
  exact mul_le_mul (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ x.hs hs) hC)
    (zpow_le_zpow_right₀ x.hv hv) (by positivity) (by positivity)

theorem add (hf : Grows f m n) (hg : Grows g i j) :
    Grows (fun x ↦ f x + g x) (max m i) (max n j) := by
  obtain ⟨C,hC,hf⟩ := hf.relax (le_max_left m i) (le_max_left n j)
  obtain ⟨D,hD,hg⟩ := hg.relax (le_max_right m i) (le_max_right n j)
  refine ⟨C+D,add_nonneg hC hD,fun x ↦ ?_⟩
  rw [add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf x) (hg x))

theorem sub (hf : Grows f m n) (hg : Grows g i j) :
    Grows (fun x ↦ f x - g x) (max m i) (max n j) := by
  obtain ⟨C,hC,hf⟩ := hf.relax (le_max_left m i) (le_max_left n j)
  obtain ⟨D,hD,hg⟩ := hg.relax (le_max_right m i) (le_max_right n j)
  refine ⟨C+D,add_nonneg hC hD,fun x ↦ ?_⟩
  rw [add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf x) (hg x))

theorem mul (hf : Grows f m n) (hg : Grows g i j) :
    Grows (fun x ↦ f x * g x) (m+i) (n+j) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C*D,mul_nonneg hC hD,fun x ↦ ?_⟩
  rw [abs_mul,zpow_add₀ x.sp.ne',zpow_add₀ x.vp.ne']
  refine (mul_le_mul (hf x) (hg x) (abs_nonneg _) ((abs_nonneg _).trans (hf x))).trans_eq ?_
  ring

theorem pow (hf : Grows f m n) (k : ℕ) :
    Grows (fun x ↦ (f x)^k) (m*k) (n*k) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C^k,pow_nonneg hC _,fun x ↦ ?_⟩
  rw [abs_pow,zpow_mul,zpow_mul x.v,zpow_natCast,zpow_natCast,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf x) _

end Grows

end Zoom

end CoulombBEC
