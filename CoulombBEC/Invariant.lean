module

public import CoulombBEC.Spectrum

/-!
# Independence of the density measure from the choice of eigenbasis
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

open scoped ENNReal
open Classical in
def inBand {b : Box} (ψ f : Amp b.N) (s : Set ℝ) (g : Amp b.N) : ℝ :=
  if gap b ψ g ∈ s then dot g f ^ 2 else 0

variable {b : Box} {S T : Set (Amp b.N)} {f : Amp b.N}

theorem inBand_nonneg (ψ f : Amp b.N) (s : Set ℝ) (g : Amp b.N) :
    0 ≤ inBand (b := b) ψ f s g := by
  unfold inBand
  split <;> positivity

theorem Complete.band_sum (hc : Complete b S) (ψ : Amp b.N)
    (hf : Domain b.side f) (hb : Boson f) (s : Set ℝ) :
    Summable (fun i : S ↦ inBand (b := b) ψ f s i.val) := by
  refine (hc.parseval hf hb).summable.of_nonneg_of_le (fun i ↦ inBand_nonneg _ _ _ _) ?_
  intro i
  unfold inBand
  split
  · exact le_rfl
  exact sq_nonneg _

theorem Complete.band_le (hc : Complete b S) (ht : Complete b T) (ψ : Amp b.N)
    (hf : Domain b.side f) (hb : Boson f) (s : Set ℝ) :
    (∑' i : S, inBand (b := b) ψ f s i.val) ≤ ∑' j : T, inBand (b := b) ψ f s j.val := by
  classical
  apply Real.tsum_le_of_sum_le (fun _ ↦ inBand_nonneg _ _ _ _)
  intro t
  let a := t.filter (fun i ↦ gap b ψ i.val ∈ s)
  let u := f - project a f
  have hu : Domain b.side u := hf.sub (hc.1.domain _ _)
  have hbu : Boson u := hb.sub (hc.1.boson _ _)
  have hu' := ht.parseval hu hbu
  have hφ := ht.parseval hf hb
  have ht' := ht.band_sum ψ hf hb s
  have hle (j : T) : dot j.val f ^ 2 ≤ dot j.val u ^ 2 + inBand (b := b) ψ f s j.val := by
    unfold inBand
    split
    · exact le_add_of_nonneg_left (sq_nonneg _)
    rename_i hj
    have hz : dot (project a f) j.val = 0 := by
      rw [hc.1.project_dot _ _ (ht.1.eigen j).1]
      refine sum_eq_zero fun i hi ↦ ?_
      have he : form b.side i.val ≠ form b.side j.val := by
        intro h
        have hm : gap b ψ i.val ∈ s := (mem_filter.mp hi).2
        exact hj (by unfold gap at hm ⊢; rwa [h] at hm)
      rw [(hc.1.eigen i).orthogonal (ht.1.eigen j) he, mul_zero]
    unfold u
    rw [dot_sub (ht.1.eigen j).1 hf (hc.1.domain _ _),
      dot_swap _ (project a f), hz, sub_zero, add_zero]
  have hmain := hφ.summable.tsum_le_tsum hle (hu'.summable.add ht')
  rw [hφ.tsum_eq, hu'.summable.tsum_add ht', hu'.tsum_eq, hc.1.mass_residual a hf] at hmain
  have he : ∑ i ∈ t, inBand (b := b) ψ f s i.val = ∑ i ∈ a, dot i.val f ^ 2 := by
    unfold a
    rw [sum_filter]
    rfl
  rw [he]
  linarith

theorem response_apply {ψ : Amp b.N} (h : Ground b ψ) (hc : Complete b S)
    (p : Wave) {s : Set ℝ} (hs : MeasurableSet s) :
    response b ψ p S s = ENNReal.ofReal
      ((∑' i : S, inBand (b := b) ψ (densityMode p ψ) s i.val) / b.N) := by
  have hs' := hc.band_sum ψ (h.1.density p) (h.2.1.density p) s
  rw [response, lines, Measure.sum_apply _ hs, ← tsum_div_const,
    ENNReal.ofReal_tsum_of_nonneg (fun i ↦ div_nonneg (inBand_nonneg _ _ _ _) b.num_pos.le)
      (hs'.div_const _)]
  refine tsum_congr fun i ↦ ?_
  rw [smul_apply, smul_eq_mul]
  by_cases hi : gap b ψ i.val ∈ s
  · simp [hi, inBand, weightAt]
  simp [hi, inBand]

theorem response_invariant {ψ : Amp b.N} (h : Ground b ψ) (hc : Complete b S)
    (ht : Complete b T) (p : Wave) : response b ψ p S = response b ψ p T := by
  ext s hs
  rw [response_apply h hc p hs, response_apply h ht p hs,
    (hc.band_le ht ψ (h.1.density p) (h.2.1.density p) s).antisymm
      (ht.band_le hc ψ (h.1.density p) (h.2.1.density p) s)]

end CoulombBEC
