module

public import CoulombBEC.MotionParameters
public import CoulombBEC.BoundedSteps

/-!
# The drift fit at arbitrary bounded relative displacement, uniform in volume
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

variable {ι : Type*} {l : Filter ι} {B : ι → Box} {f : (i : ι) → Amp (B i).N}
    {G : (i : ι) → FieldFn (B i).N} {W δ : ℝ}

theorem moving (h : Ground b ψ) (hw : RealWave F ψ) (hd : 1 ≤ b.density) (hW : 0 ≤ W) :
    Moving b F W (W*√(staticConstant/4)) := by
  intro a t ht
  have hk := hw.translation_le h.1 (axis_chord b.side t a)
  apply le_of_sq_le_sq _ (by positivity)
  rw [len_step,mul_pow,sq_sqrt (by have := staticConstant_pos; positivity),div_le_iff₀ b.vol_pos]
  have hs := uniform_kinetic h hd
  have hn : 0 ≤ kinetic b.side ψ := kinetic_nonneg ..
  have he : t^2 ≤ W^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  exact (hk.trans (mul_le_mul he hs hn (sq_nonneg _))).trans_eq (by ring)

theorem bounded_motion (h : ∀ i, Ground (B i) (f i)) (hw : ∀ i, RealWave (G i) (f i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hW : 0 < W) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ z, siteRadius (B i).side z ≤ W →
      Fitted (B i) (G i) z δ C δ := by
  let L := W*√(staticConstant/4)
  have hL : 0 ≤ L := by unfold L; positivity
  have ho : 0 < overhead W L := by unfold overhead; positivity
  let α := min 1 (δ/overhead W L)
  have ha : 0 < α := lt_min one_pos (by positivity)
  have hx : overhead W L * α ≤ δ := (le_div_iff₀' ho).mp (min_le_right ..)
  have hs : 3*W*α ≤ δ := le_trans (mul_le_mul_of_nonneg_right
    (by unfold overhead; nlinarith only [mul_nonneg hW.le hL]) ha.le) hx
  obtain ⟨C,hC,hg⟩ := local_motion h hw hl hd ha (min_le_left ..)
  refine ⟨3*W*C,by positivity,?_⟩
  filter_upwards [hg,hd.eventually (eventually_ge_atTop 1)] with i hi hj z hz
  exact (hi.all (hw i).lp ha.le hC hL (moving (h i) (hw i) hj hW.le) z hz).enlarge
    hs le_rfl hx

end Walk

end CoulombBEC
