module

public import CoulombBEC.RegionCut

/-!
# Bilinear operator caps for superpositions and individual faces
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable {u v : A → ℝ} {S : A → Prop} {U M L : ℝ}

theorem crowd_dom (Y : Family N A) (h : ∀ x, u x ≤ L * v x) :
    crowd u Y ≤ L * crowd v Y := by
  rw [crowd,crowd,mul_expect]
  exact expect_le_expect fun _ _ ↦ h _

variable [Fintype A]

theorem zone_cut (hl : 0 ≤ L) (hm : 0 ≤ M) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (h₁ : (𝔼 x,u x) ≤ 1) (h₂ : (𝔼 x,v x) ≤ 1)
    (he : ∀ x, u x ≤ L*roof S U x) (hg : ∀ x, v x ≤ L*roof S U x) :
    Cut (N:=N) (zone S U M) u v (L*M) :=
  ⟨mul_nonneg hl hm,hu,hv,h₁,h₂,zone_stable hu hv he hg M,
    fun Y hy ↦ (crowd_dom Y he).trans (mul_le_mul_of_nonneg_left hy hl),
    fun Y hy ↦ (crowd_dom Y hg).trans (mul_le_mul_of_nonneg_left hy hl)⟩

theorem zone_clamp (hm : 0 ≤ M) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (h₁ : (𝔼 x,u x) = 1) (h₂ : (𝔼 x,v x) = 1)
    (he : ∀ x, u x ≤ roof S U x) (hg : ∀ x, v x ≤ roof S U x)
    (hd : ∀ x, u x * v x = 0) :
    Clamp (N:=N) (zone S U M) u v M := by
  have ha (x) : u x ≤ 1*roof S U x := by simpa only [one_mul] using he x
  have hb (x) : v x ≤ 1*roof S U x := by simpa only [one_mul] using hg x
  refine ⟨?_,?_,?_,hd⟩
  · simpa only [one_mul] using zone_cut (N:=N) zero_le_one hm hu hv h₁.le h₂.le ha hb
  · simpa only [one_mul] using zone_cut (N:=N) zero_le_one hm hu hu h₁.le h₁.le ha ha
  simpa only [one_mul] using zone_cut (N:=N) zero_le_one hm hv hv h₂.le h₂.le hb hb

end Turn

end CoulombBEC
