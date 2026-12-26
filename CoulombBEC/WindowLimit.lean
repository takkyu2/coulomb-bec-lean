module

public import CoulombBEC.WindowLow

/-!
# Turning a family of finite position comparisons into the uniform depletion law
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

/-- The side, window radius and grid spacing have the same physical units.
The integer grid may be chosen separately for each box. -/
def WindowTest (b : Box) (W δ : ℝ) : Prop :=
  ∃ (n : ℕ) (μ : Measure Site) (f : Amp b.N) (F : FieldFn b.N),
    96 ≤ n ∧ b.side ≤ W * n ∧ IsProbabilityMeasure μ ∧
    (∀ᵐ z ∂μ, siteRadius b.side z ≤ W) ∧ Ground b f ∧ RealWave F f ∧
    ∀ i r, r ≤ n/24 → windowTransfer μ F (slabOffset n i r) ≤ b.volume * δ

variable {b : Box} {g : State b.N} {W δ : ℝ}

theorem window_to_low (h : ComplexGround b g) (hw : 1 ≤ W) (hδ : 0 ≤ δ)
    (ht : W ≤ b.side → WindowTest b W δ) :
    Low (energy b.side) (occupations g) ((1/(2*W))^2) (b.volume * (24576*δ)) := by
  have ha : 0 < W := zero_lt_one.trans_le hw
  have hu : 0 < 1/(2*W) := by positivity
  have hh (n : ℕ) (hs : b.side ≤ W * n) : 1/(2*W) ≤ n * mesh b.side := by
    rw [mesh,← mul_div_assoc,div_le_div_iff₀ (by positivity) b.side_pos]
    have hp := mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (show 0 ≤ W * (n:ℝ) by positivity)
    linarith only [hs,hp,b.side_pos]
  by_cases hl : W ≤ b.side
  · obtain ⟨n,μ,f,F,hn,hb,hμ,hs,hf,hF,hc⟩ := ht hl
    have he : occupations g = outside f := funext (h.count_eq hf)
    rw [he,show b.volume * (24576*δ) = 24576*(b.volume*δ) by ring]
    exact hF.transfer_low b.side_pos hn hu (by field_simp; norm_num) (hh n hb) hs hc
  have hp : 1/(2*W) ≤ mesh b.side := by simpa using hh 1 (by simpa using (le_of_not_ge hl))
  intro s hs
  have hz (k) (hk : k ∈ s) : k = 0 := by
    by_contra hne
    exact (not_le.mpr (hs k hk)) (pow_le_pow_left₀ hu.le (hp.trans
        (mesh_le_norm (mesh_pos b.side_pos) hne)) 2)
  rw [sum_eq_zero fun k hk ↦ by simp [hz k hk,occupations]]
  exact mul_nonneg b.vol_pos.le (by positivity)

theorem window_depletion_limit {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} (h : ∀ i, ComplexGround (B i) (f i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (ht : ∀ δ : ℝ, 0 < δ → ∃ W : ℝ, 1 ≤ W ∧
      ∀ᶠ i in l, W ≤ (B i).side → WindowTest (B i) W δ) :
    Tendsto (fun i ↦ (B i).density * (1 - complexQ (f i)) - boxSum (B i).side) l (𝓝 0) ∧
    Tendsto (fun i ↦ occupationDistance (B i) (f i)) l (𝓝 0) := by
  apply tight_depletion h hl hd
  intro ε hε
  obtain ⟨W,hw,hc⟩ := ht (ε/24576) (by positivity)
  have := zero_lt_one.trans_le hw
  refine ⟨1/(2*W),by positivity,?_⟩
  filter_upwards [hc] with i hi
  convert window_to_low (h i) hw (by positivity : 0 ≤ ε/24576) hi using 2
  ring

end CoulombBEC
