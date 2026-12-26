module

public import CoulombBEC.PacketSelector

/-!
# Changing a fixed set of labels to a position-dependent selection
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ι : Type} {s : Finset ι} {u : ι → Config N}
    {c : ι → ℝ} {ℓ C : ℝ} {F : FieldFn N}

open Classical in
def variants (s : Finset ι) : Finset (Option ι) :=
  insert none (s.map ⟨some,fun _ _ ↦ Option.some.inj⟩)

theorem sum_variants {M : Type*} [AddCommMonoid M] (s : Finset ι) (f : Option ι → M) :
    ∑ j ∈ variants s, f j = f none + ∑ j ∈ s, f (some j) := by
  classical
  simp [variants]
  rfl

theorem variant_cases {P : Option ι → Prop} (h : P none) (hs : ∀ j ∈ s, P (some j)) :
    ∀ i ∈ variants s, P i := by
  classical
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact h
  rcases mem_map.mp hi with ⟨j,hj,rfl⟩
  exact hs j hj

def packetJet (ℓ : ℝ) (s : Finset ι) (u : ι → Config N) (c : ι → ℝ)
    (a : Axis N) := trigSum s u fun j ↦ c j * component ℓ (u j) a

def packetSpread (ℓ : ℝ) (s : Finset ι) (u : ι → Config N) (c : ι → ℝ) :=
  ∑ j ∈ s, c j * free ℓ (u j)

def selectionEnergy (ℓ : ℝ) (s : Finset ι) (u : ι → Config N) (c : ι → ℝ) (X : Torus N) :=
  2 * jetEnergy (packetJet ℓ s u c) X + ‖trigSum s u c X‖^2 * packetSpread ℓ s u c

structure PacketCentered (ℓ : ℝ) (s : Finset ι) (u : ι → Config N) (c : ι → ℝ) : Prop where
  weights : ∀ j ∈ s, 0 ≤ c j
  total : ∑ j ∈ s, c j = 1
  center : ∀ a, ∑ j ∈ s, c j * component ℓ (u j) a = 0

theorem selection_cont (ℓ : ℝ) (s : Finset ι) (u : ι → Config N) (c : ι → ℝ) :
    Continuous (selectionEnergy ℓ s u c) :=
  (continuous_const.mul (trig_observable ℓ s u c).energy_cont).add
    (((trig_observable ℓ s u c).cont.1.norm.pow _).mul continuous_const)

def missJet (ℓ : ℝ) (s : Finset ι) (u : ι → Config N) (c : ι → ℝ)
    (j : ι) (a : Axis N) (X : Torus N) := missD (trigSum s u c X) (packetJet ℓ s u c a X)
      (character (-u j) X) (component ℓ (u j) a)

theorem miss_observable (ℓ : ℝ) (s : Finset ι) (u : ι → Config N) (c : ι → ℝ) (j : ι) :
    Observable ℓ (fun X ↦ miss (trigSum s u c X) (character (-u j) X)) (missJet ℓ s u c j) := by
  refine ((Observable.constant ℓ 1).sub
    ((trig_observable ℓ s u c).conjugate.mul (Observable.phase (u j)))).congr ?_ ?_
  · simp [miss]
  · intro a X
    simp only [missJet,missD,packetJet]
    ring

theorem PacketCentered.energy (hc : PacketCentered ℓ s u c) (X : Torus N) :
    jetEnergy (packetJet ℓ s u c) X + ∑ j ∈ s, c j * jetEnergy (missJet ℓ s u c j) X =
    selectionEnergy ℓ s u c X := by
  unfold selectionEnergy jetEnergy packetSpread
  simp only [free_components,mul_sum]
  rw [sum_comm (s := s),sum_comm (s := s)]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← mul_sum]
  exact selector_deriv (v := fun j ↦ character (-u j) X)
    (fun _ _ ↦ character_norm _ _) hc.total (hc.center a) (trigSum s u c X) (packetJet ℓ s u c a X)

theorem PacketCentered.cross (hc : PacketCentered ℓ s u c) (a : Axis N) (X : Torus N) :
    conj (trigSum s u c X) * packetJet ℓ s u c a X +
      ∑ j ∈ s, (c j : ℂ) * (conj (miss (trigSum s u c X) (character (-u j) X)) *
      missJet ℓ s u c j a X) = 0 := by
  refine selector_cross (v := fun j ↦ character (-u j) X) (fun _ _ ↦ character_norm _ _)
    rfl ?_ hc.total (hc.center a)
  simp only [packetJet,trigSum,Complex.ofReal_mul,mul_assoc]

theorem PacketCentered.select (hc : PacketCentered ℓ s u c) (hf : MemLp F 2 volume)
    {H Q : Torus N → ℝ} (hh : Continuous H) (hq : Continuous Q)
    (h₀ : JetBound ℓ C F H) (h₁ : JetBound ℓ C F (fun X ↦ H X + Q X)) :
    JetBound ℓ C F (fun X ↦ H X +
      (Q X * ‖trigSum s u c X‖^2 - C * selectionEnergy ℓ s u c X)) := by
  let V : Option ι → FieldFn N := fun j ↦ j.elim (trigSum s u c)
    (fun i X ↦ miss (trigSum s u c X) (character (-u i) X))
  let W : Option ι → Axis N → FieldFn N :=
    fun j ↦ j.elim (packetJet ℓ s u c) (missJet ℓ s u c)
  let L : Option ι → Torus N → ℝ := fun j ↦ j.elim (fun X ↦ H X + Q X) (fun _ ↦ H)
  let w (j : Option ι) := j.elim 1 c
  have hm (X : Torus N) : ∑ i ∈ variants s, w i * ‖V i X‖^2 = 1 := by
    simp only [sum_variants,w,V,Option.elim_none,Option.elim_some,one_mul]
    exact selector_mass hc.total (v := fun j ↦ character (-u j) X)
      (fun j _ ↦ character_norm _ _) rfl
  intro U dU hU
  refine JetBound.partition (K := fun X ↦ H X +
    (Q X * ‖trigSum s u c X‖^2 - C * selectionEnergy ℓ s u c X)) (w := w) (V := V) (dV := W) (H := L) (s := variants s) hf
    (variant_cases zero_le_one hc.weights)
    (variant_cases (trig_observable ℓ s u c) (fun j _ ↦ miss_observable ℓ s u c j))
    (variant_cases (hh.add hq) (fun _ _ ↦ hh))
    (hh.add ((hq.mul ((trig_observable ℓ s u c).cont.1.norm.pow _)).sub
      (continuous_const.mul (selection_cont ℓ s u c))))
    (variant_cases h₁ (fun _ _ ↦ h₀)) hm ?_ ?_ hU
  · intro a X
    simp only [sum_variants,w,V,W,Option.elim_none,Option.elim_some,Complex.ofReal_one,one_mul]
    exact hc.cross a X
  · intro X
    have hm' := hm X
    simp only [sum_variants,w,V,L,W,Option.elim_none,Option.elim_some,one_mul] at hm' ⊢
    rw [hc.energy]
    simp only [mul_left_comm _ (H X),← mul_sum]
    exact le_of_eq (by linear_combination -H X * hm')

end CoulombBEC
