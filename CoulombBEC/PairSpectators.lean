module

public import CoulombBEC.PairDependence

/-!
# Swapping spectators and exact derivative cancellation at coincidence
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ R ε : ℝ} {i j k l : Fin N} {X : Torus N} {p : Wave}
variable {Y : Torus N}

theorem site_switch (X : Torus N) (he : site X k = site X l) (z : Site) (m : Fin N) :
    site (X + place k z) m = site (X + place l z) (Equiv.swap k l m) := by
  by_cases hn : k = l
  · subst l; simp
  by_cases hk : m = k
  · subst m; simp [he]
  by_cases hl : m = l
  · subst m; simp [hn,hk,he]
  simp [hk,hl,Equiv.swap_apply_of_ne_of_ne hk hl]

theorem flatSq_eq_sites (ℓ : ℝ) {k l : Fin N} (hi : site X i = site Y i)
    (hk : site X k = site Y l) : flatSq ℓ i k X = flatSq ℓ i l Y := by
  simp only [flatSq,flatAt,scaledShape,Pi.smul_apply,Pi.add_apply,liftPair,relativeSite,hi,hk]

theorem repel_eq_sites (ℓ σ : ℝ) {k l : Fin N} (hi : site X i = site Y i)
    (hk : site X k = site Y l) : repel ℓ σ i k X = repel ℓ σ i l Y := by
  simp only [repel,safeSq,Pi.add_apply,Pi.smul_apply,Function.comp_apply,flatSq_eq_sites ℓ hi hk]

theorem gate_switch (ℓ σ : ℝ) (hk : k ∈ spectators i j) (hl : l ∈ spectators i j)
    (h : ∀ m, site X m = site Y (Equiv.swap k l m)) :
    gate ℓ σ i j X = gate ℓ σ i j Y := by
  have hi : Equiv.swap k l i = i :=
    Equiv.swap_apply_of_ne_of_ne (mem_spectators.mp hk).2.symm (mem_spectators.mp hl).2.symm
  have hj : Equiv.swap k l j = j :=
    Equiv.swap_apply_of_ne_of_ne (mem_spectators.mp hk).1.symm (mem_spectators.mp hl).1.symm
  have hm (m : Fin N) (ha : m ∈ spectators i j) : Equiv.swap k l m ∈ spectators i j := by
    refine mem_spectators.mpr ⟨?_,?_⟩
    · exact fun he ↦ (mem_spectators.mp ha).1 ((Equiv.swap k l).injective (he.trans hj.symm))
    exact fun he ↦ (mem_spectators.mp ha).2 ((Equiv.swap k l).injective (he.trans hi.symm))
  have hu := (h i).trans (congrArg (site Y) hi)
  have hv := (h j).trans (congrArg (site Y) hj)
  have ht : surround ℓ σ i j X = surround ℓ σ i j Y := by
    rw [surround,Finset.sum_apply,Finset.sum_apply]
    exact sum_bij' (fun m _ ↦ Equiv.swap k l m) (fun m _ ↦ Equiv.swap k l m)
      hm hm (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun m _ ↦ repel_eq_sites ℓ σ hu (h m))
  simp only [gate,Function.comp_apply,isolation,Pi.smul_apply,Pi.mul_apply,
    ht,flatSq_eq_sites ℓ hu hv]

variable {b : Box} {i j k l : Fin b.N} {X : Torus b.N}

theorem flow_at_contact (R ε : ℝ) (p : Wave) (hk : k ∈ spectators i j) (hl : l ∈ spectators i j)
    (he : site X k = site X l) (a : Axis b.N) (c : Three) :
    pD b.side (k,c) (closeFlow b R ε p (i,j) a) X =
      pD b.side (l,c) (closeFlow b R ε p (i,j) a) X := by
  have hf (z : Site) : closeFlow b R ε p (i,j) a (X + place k z) =
      closeFlow b R ε p (i,j) a (X + place l z) := by
    have hg := gate_switch b.side (ε/2) hk hl (site_switch X he z)
    obtain ⟨hj,hi⟩ := mem_spectators.mp hk
    obtain ⟨hj',hi'⟩ := mem_spectators.mp hl
    simp only [closeFlow,opposite,flowPart,Pi.smul_apply,Pi.mul_apply,complexifyField,hg,
      driftProfile,pairArgument,Finset.sum_apply,pairCoord,coordAt,scaledShape,liftPair,
      bandGreen,sep,relativeSite,character_kick,site_add,site_place_ne _ hi.symm,
      site_place_ne _ hj.symm,site_place_ne _ hi'.symm,site_place_ne _ hj'.symm]
  simp only [pD,Pi.smul_apply,axisD,← place_axis,hf]

end CoulombBEC
