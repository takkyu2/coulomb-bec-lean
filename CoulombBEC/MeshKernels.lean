module

public import CoulombBEC.TwistedKernel
public import CoulombBEC.MeshIntegral

/-!
# From the essential supremum estimate to finite weighted transfer matrices
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {N : ℕ} {K : Torus N → Torus N → ℝ} {b : Box} {E s δ c : ℝ} {U : Torus b.N → ℝ}

abbrev Sites (N : ℕ) (m : ℕ+) := Fin N → Cell m.val

def gridMatrix (K : Torus N → Torus N → ℝ) (m : ℕ+) (a b : Sites N m) :=
  K (meshConfig a) (meshConfig b)

def CloseRows (K : Torus N → Torus N → ℝ) {m : ℕ+} (k : Sites N m → Sites N m → ℝ) (δ : ℝ) :=
  ∀ᵐ X, ∀ᵐ Y, |k (meshLabels m.val X) (meshLabels m.val Y) - K X Y| ≤ δ

theorem continuous_rows (hk : Continuous (Function.uncurry K)) (hd : 0 < δ) :
    ∀ᶠ m : ℕ+ in atTop, CloseRows K (gridMatrix K m) δ := by
  filter_upwards [configuration_close hk hd] with m hm
  exact ae_of_all _ fun X ↦ ae_of_all _ fun Y ↦ hm X Y

theorem cap_rows (hl : 1 < b.side/2) (E : ℝ) (hs : 0 < s) (hu : Continuous U) (hd : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ m : ℕ+ in atTop,
      CloseRows (twistedStep b.side s U (boltzWeight b E s))
        (gridMatrix (twistedStep b.side s U (capWeight b E s ρ)) m) δ := by
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image (twistedHeat_cont b.side_pos hs hu).norm.continuousOn
  have hc : 0 < |M|+1 := by positivity
  filter_upwards [self_mem_nhdsWithin,capWeight_limit hl E hs (div_pos (half_pos hd) hc)]
    with ρ hr ha
  filter_upwards [continuous_rows (twistedStep_cont b.side_pos hs hu
    (capWeight_cont b E s hr)) (half_pos hd)] with m hm
  filter_upwards [hm,ha] with X hx he
  filter_upwards [hx] with Y hy
  refine (abs_sub_le _ (twistedStep b.side s U (capWeight b E s ρ) X Y) _).trans
    ((add_le_add hy ?_).trans_eq (add_halves δ))
  have hY : |twistedHeat b.side s U X Y| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hM (Set.mem_image_of_mem _ (Set.mem_univ (X,Y)))
  rw [twistedStep,twistedStep,← sub_mul,abs_mul]
  exact (mul_le_mul he (hY.trans (by linarith [le_abs_self M])) (abs_nonneg _)
    (by positivity)).trans_eq (div_mul_cancel₀ _ hc.ne')

theorem KernelCap.matrix (hc : KernelCap K c) {m : ℕ+} {k : Sites N m → Sites N m → ℝ}
    (hd : 0 ≤ δ) (hk : CloseRows K k δ) : MatrixCap k (δ+c) :=
  (configuration_mesh m.val N).transfer hc hd hk

theorem KernelCap.slack (hc : KernelCap K c) {m : ℕ+} {k : Sites N m → Sites N m → ℝ}
    (hd : c < δ) (hk : CloseRows K k (δ-c)) : MatrixCap k δ := by
  simpa only [sub_add_cancel] using hc.matrix (sub_nonneg.mpr hd.le) hk

end CoulombBEC
