module

public import CoulombBEC.Slices

/-!
# Lower bound on the diagonal of the two-particle density at finite cutoff
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

variable {N : ℕ} {L ε : ℝ} {s : Finset (Config N)} {f : Amp N}

def screenedSite (L ε : ℝ) (i : Fin N) (X : Torus N) :=
  screen L ε (univ.erase i) (site X) (site X i)

theorem screened_continuous (hL : 0 < L) (hn : 0 < (N:ℝ)) (he : 0 < ε) (i : Fin N) :
    Continuous (screenedSite L ε i) := by
  have hc (a b : Fin N) : Continuous (fun X ↦ sampler L (site X a - site X b)) :=
    (sampler_continuous hL).comp ((continuous_site a).sub (continuous_site b))
  unfold screenedSite screen
  refine continuous_finsetSum _ fun j _ ↦ ?_
  suffices hf : Continuous (fun X ↦ attenuate ε N (sampleRow L (univ.erase i) (site X) j)) from
    (hc i j).mul hf
  have hr : Continuous (fun X ↦ sampleRow L (univ.erase i) (site X) j) :=
    continuous_finsetSum _ fun k _ ↦ hc j k
  unfold attenuate
  apply Continuous.div continuous_const
  · exact continuous_const.add ((continuous_const.mul hr).div_const _)
  intro X
  have hu := sampleRow_nn hL (univ.erase i) (site X) j
  positivity

theorem screen_replace (L ε : ℝ) (i : Fin N) (X : Torus N) (r : Site) :
    screenedSite L ε i (replace X i r) = screen L ε (univ.erase i) (site X) r := by
  rw [screenedSite,site_replace]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [site_replace_ne X (mem_erase.mp hj).1]
  congr 2
  refine sum_congr rfl fun k hk ↦ ?_
  rw [site_replace_ne X (mem_erase.mp hj).1,site_replace_ne X (mem_erase.mp hk).1]

theorem int_site (hL : 0 < L) (hn : 0 < (N:ℝ)) (he : 0 < ε)
    (s : Finset (Config N)) (f : Amp N) (i : Fin N) :
    (∫ X, screenedSite L ε i X * ‖expansion s id f X‖^2) ≤
    (∑ j ∈ univ.erase i, ∫ X, ‖expansion s id f (replace X i (site X j))‖^2) +
    (N:ℝ)/ε * (∫ X, sliceCost L s f i X) := by
  let G (X : Torus N) := screenedSite L ε i X * ‖expansion s id f X‖^2
  have hc : Continuous G :=
    (screened_continuous hL hn he i).mul ((expansion_continuous _ _ _).norm.pow 2)
  have hi : Integrable (fun Y : Torus N × Site ↦ G (replace Y.1 i Y.2))
      (volume.prod volume) := (hc.comp (continuous_replace i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hj (j : Fin N) : Integrable (fun X ↦ ‖expansion s id f (replace X i (site X j))‖^2) :=
    torus_integrable (((expansion_continuous _ _ _).comp ((continuous_replace i).comp
      (continuous_id.prodMk (continuous_site j)))).norm.pow 2)
  have hk := torus_integrable (cost_continuous L s f i)
  change (∫ X, G X) ≤ _
  rw [← replace_integral i hc,← integral_finsetSum _ fun j _ ↦ hj j,← integral_const_mul,
    ← integral_add (integrable_finsetSum _ fun j _ ↦ hj j) (hk.const_mul _)]
  refine integral_mono hi.integral_prod_left
    ((integrable_finsetSum _ fun j _ ↦ hj j).add (hk.const_mul _)) fun X ↦ ?_
  have hu := screened_trace hL hn he (univ.erase i) (site X) (sliceWaves s i) (sliceCoeff s f i X)
  simp only [slice_wave] at hu
  simpa only [G,screen_replace,sliceCost] using hu

theorem OnCore.diagonal (hf : OnCore s f) (hL : 0 < L) (hn : 0 < (N:ℝ)) (he : 0 < ε) :
    ((1-2*ε) * (N:ℝ)^2 - N * sampler L 0) * mass f ≤
    contact f + (N:ℝ)/ε * ∑ i, ∑ x ∈ s, (32 * energy L (x i) + 8 * energy L (x i)^2) * f x^2 := by
  have hi (i : Fin N) : Integrable (fun X ↦ screenedSite L ε i X * ‖expansion s id f X‖^2) :=
    torus_integrable ((screened_continuous hL hn he i).mul
      ((expansion_continuous s id f).norm.pow 2))
  have hm : (∫ X, ‖expansion s id f X‖^2) = mass f :=
    (expansion_inj s id f (Set.injOn_id _)).trans hf.mass_eq.symm
  rw [← hm,← integral_const_mul,hf.contact_eq,mul_sum,← sum_add_distrib]
  calc
    _ ≤ ∫ X, ∑ i, screenedSite L ε i X * ‖expansion s id f X‖^2 := by
      refine integral_mono ((torus_integrable
        ((expansion_continuous s id f).norm.pow 2)).const_mul _)
        (integrable_finsetSum _ fun i _ ↦ hi i) fun X ↦ ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (offdiag_coverage hL hn he (site X)) (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_finsetSum _ fun i _ ↦ hi i]
      refine sum_le_sum fun i _ ↦ ?_
      rw [← cost_int]
      exact int_site hL hn he s f i

end CoulombBEC
