module

public import CoulombBEC.PairPower

/-!
# A compact coefficient box absorbs all the derivatives at the point of evaluation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ P : ℝ} {f : Amp N} {t : Finset Wave}

theorem field_continuous (hf : Domain ℓ f) (t : Finset Wave) :
    Continuous (fun c : Wave → ℝ ↦ fieldPower t c f) := by
  simp only [fieldPower,tagged_probe,← dot_self,probe_dot hf]
  exact continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
    continuous_finsetSum _ fun _ _ ↦ by fun_prop

theorem field_smul (t : Finset Wave) (r : ℝ) (c : Wave → ℝ) (f : Amp N) :
    fieldPower t (fun p ↦ r*c p) f = r^2 * fieldPower t c f := by
  have he (i : Fin N) : taggedField t (fun p ↦ r*c p) f i = r • taggedField t c f i := by
    rw [tagged_probe,tagged_probe,probe,probe,smul_sum]
    exact sum_congr rfl fun z _ ↦ by rw [mul_smul]
  simp only [fieldPower,he,mass_scale,mul_sum]

theorem field_congr {c d : Wave → ℝ} (he : ∀ p ∈ t, c p = d p) (f : Amp N) :
    fieldPower t c f = fieldPower t d f := by
  have hh (i) : taggedField t c f i = taggedField t d f i := by
    unfold taggedField onSites
    exact sum_congr rfl fun p hp ↦ by rw [modeField,modeField,he p hp]
  simp only [fieldPower,hh]

theorem waveD_le (ht : underRadius ℓ P t) (hP : 0 < P) (c : Wave → ℝ)
    (a : Fin 3) {p : Wave} (hp : p ∈ t) :
    |waveD ℓ a c p| ≤ |c p| * P := by
  rw [waveD,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hh := ht p hp
  rw [energy_components] at hh
  have hu := (single_le_sum (f := fun k ↦ ((p k:ℝ) * mesh ℓ)^2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ a)).trans hh
  nlinarith [sq_abs ((p a:ℝ) * mesh ℓ)]

theorem field_max (hf : Domain ℓ f) (ht : underRadius ℓ P t) (hP : 0 < P)
    (c : Wave → ℝ) : ∃ d : Wave → ℝ, (∀ p, |d p| ≤ |c p|) ∧
    fieldPower t c f ≤ fieldPower t d f ∧
    ∀ a, fieldPower t (waveD ℓ a d) f ≤ P^2 * fieldPower t d f := by
  let z := fun p ↦ |c p|
  have hc : c ∈ Set.Icc (-z) z := ⟨fun p ↦ neg_abs_le _,fun p ↦ le_abs_self _⟩
  obtain ⟨d,hd,hm⟩ := (isCompact_Icc (a := -z) (b := z)).exists_isMaxOn
    ⟨c,hc⟩ (field_continuous hf t).continuousOn
  have hu (p) : |d p| ≤ |c p| := abs_le.mpr ⟨hd.1 p, hd.2 p⟩
  refine ⟨d,hu,hm hc,fun a ↦ ?_⟩
  let w (p : Wave) := if p ∈ t then waveD ℓ a d p / P else 0
  have hw (p) : |w p| ≤ z p := by
    unfold w z
    split
    · rename_i hp
      rw [abs_div,abs_of_pos hP,div_le_iff₀ hP]
      exact (waveD_le ht hP d a hp).trans (mul_le_mul_of_nonneg_right (hu p) hP.le)
    simp
  have hx : w ∈ Set.Icc (-z) z :=
    ⟨fun p ↦ (abs_le.mp (hw p)).1,fun p ↦ (abs_le.mp (hw p)).2⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hm hx) (sq_nonneg P))
  rw [← field_smul]
  exact field_congr (fun p hp ↦ by simp [w,hp,mul_div_cancel₀ _ hP.ne']) _

end CoulombBEC
