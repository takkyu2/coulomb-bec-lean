module

public import CoulombBEC.Simple
public import CoulombBEC.Clipping
public import CoulombBEC.Parity

/-!
# The labelled and canonical ground energies agree
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f : Amp N}

def relabel (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Config N) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp

theorem relabel_free (ℓ : ℝ) (x : Config N) (σ : Equiv.Perm (Fin N)) :
    free ℓ (relabel σ x) = free ℓ x := free_perm _ _ _

theorem Domain.rename (h : Domain ℓ f) (σ : Equiv.Perm (Fin N)) :
    Domain ℓ (f ∘ relabel σ) := by
  refine ⟨(relabel σ).summable_iff.mpr h.1,?_⟩
  simpa only [Function.comp_def,relabel_free] using (relabel σ).summable_iff.mpr h.2

theorem mass_rename (f : Amp N) (σ : Equiv.Perm (Fin N)) :
    mass (f ∘ relabel σ) = mass f := (relabel σ).tsum_eq (fun x ↦ f x ^ 2)

theorem kinetic_rename (ℓ : ℝ) (f : Amp N) (σ : Equiv.Perm (Fin N)) :
    kinetic ℓ (f ∘ relabel σ) = kinetic ℓ f := by
  simpa only [Function.comp_apply,relabel_free,kinetic] using
    (relabel σ).tsum_eq (fun x ↦ free ℓ x * f x ^ 2)

theorem pairs_rename (f : Amp N) (σ : Equiv.Perm (Fin N)) (p : Wave) :
    pairs (f ∘ relabel σ) (f ∘ relabel σ) p = pairs f f p := by
  unfold pairs
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [σ.injective.eq_iff]
  split_ifs
  · rfl
  have ht : transfer (σ i) (σ j) p ∘ σ = transfer i j p := by
    change kick (σ i) p ∘ σ - kick (σ j) p ∘ σ = _
    rw [kick_comp,kick_comp]; rfl
  unfold corr
  conv_rhs => rw [← (relabel σ).tsum_eq]
  refine tsum_congr fun x ↦ ?_
  change f (x ∘ σ) * f (x ∘ σ + (transfer (σ i) (σ j) p ∘ σ)) = _
  rw [ht]
  rfl

theorem form_rename (ℓ : ℝ) (f : Amp N) (σ : Equiv.Perm (Fin N)) :
    form ℓ (f ∘ relabel σ) = form ℓ f := by
  simp only [form,kinetic_rename,interaction,pairs_rename]

variable {b : Box} {E : ℝ} {ψ : Amp b.N}

theorem Bottom.symmetric (h : Bottom b E) (hf : Minimizes b E ψ) : Boson ψ := by
  intro σ x
  have hg : Minimizes b E (ψ ∘ relabel σ) := ⟨hf.1.rename σ,by rw [form_rename,mass_rename,hf.2]⟩
  exact congrFun (h.unique_at_zero hg hf rfl) x

theorem Bottom.even (h : Bottom b E) (hf : Minimizes b E ψ) : reflect ψ = ψ := by
  have hg : Minimizes b E (reflect ψ) := ⟨hf.1.reflect,by rw [form_reflect,mass_reflect,hf.2]⟩
  exact h.unique_at_zero hg hf (by simp [reflect])

theorem Ground.bottom (h : Ground b ψ) : Bottom b (form b.side ψ) := by
  obtain ⟨g,hg,hm,hb⟩ := full_exists b
  have hs := hb.symmetric (ψ := g) ⟨hg,by rw [hm,mul_one]⟩
  have hh := h.2.2.2 _ hg hs
  rw [hm,mul_one] at hh
  exact fun φ hd ↦ (mul_le_mul_of_nonneg_right hh (mass_nonneg _)).trans (hb _ hd)

theorem Ground.minimizes (h : Ground b ψ) : Minimizes b (form b.side ψ) ψ :=
  ⟨h.1,by rw [h.2.2.1,mul_one]⟩

theorem Ground.even (h : Ground b ψ) : reflect ψ = ψ := h.bottom.even h.minimizes

theorem Ground.stationary (h : Ground b ψ) {g : Amp b.N} (hg : Domain b.side g) :
    shiftForm b.side (form b.side ψ) ψ g = 0 :=
  h.bottom.stationary h.minimizes hg

theorem Ground.nonzero (h : Ground b ψ) : ψ ≠ 0 := by
  intro he
  have hm := h.2.2.1
  simp [he] at hm

theorem Ground.vacuum (h : Ground b ψ) : ψ 0 ≠ 0 :=
  mt (h.bottom.vanish h.minimizes) h.nonzero

theorem Ground.only_sign (h : Ground b ψ) {φ : Amp b.N} (hg : Ground b φ) :
    φ = ψ ∨ φ = -ψ := by
  have he : form b.side φ = form b.side ψ := by
    simpa [h.2.2.1,hg.2.2.1] using
      le_antisymm (show form b.side φ ≤ form b.side ψ by
        simpa [h.2.2.1] using hg.bottom _ h.1)
        (show form b.side ψ ≤ form b.side φ by simpa [hg.2.2.1] using h.bottom _ hg.1)
  have hp := hg.minimizes
  rw [he] at hp
  have hh := h.bottom.simple hp h.minimizes h.nonzero
  have hm := hg.2.2.1
  rw [hh,mass_scale,h.2.2.1,mul_one] at hm
  rcases sq_eq_one_iff.mp hm with ha | ha
  · exact Or.inl (by simpa [ha] using hh)
  · exact Or.inr (by simpa [ha] using hh)

end CoulombBEC
