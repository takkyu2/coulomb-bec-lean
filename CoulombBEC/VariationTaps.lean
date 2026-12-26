module

public import CoulombBEC.Variation
public import CoulombBEC.TapFamily

/-!
# Linearization of local averages and the smoothed absorption operator
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {I J : Type} [Fintype I] [Fintype J]
    {P : J → J → ℝ} {f : J → ℝ} {A : Torus N → I → ℝ} {R : Torus N → I → J → ℝ}
variable {x : Axis N} {X : Torus N} {a' : I → ℝ} {r' : I → J → ℝ} {v : J → ℝ}
    {H : Torus N → J → ℝ}

def tapShift (r r' : I → J → ℝ) (h : J → ℝ) (i : I) :=
  ∑ z, 2 * r i z * r' i z * h z

def jointShift (a a' : I → ℝ) (r r' : I → J → ℝ) (i : I) (y : J) :=
  a' i * r i y + a i * r' i y

def tapForce (a a' : I → ℝ) (r r' : I → J → ℝ) (h : J → ℝ) (y : J) :=
  ∑ i, (2 * (a i * r i y) * jointShift a a' r r' i y * tapValue r h i +
    (a i * r i y)^2 * tapShift r r' h i)

omit [Fintype I] in
theorem Varies.label (hr : ∀ i y, Varies ℓ x X (fun Y ↦ R Y i y) (r' i y))
    (hh : ∀ y, Varies ℓ x X (fun Y ↦ H Y y) (v y)) (i : I) :
    Varies ℓ x X (fun Y ↦ tapValue (R Y) (H Y) i)
      (tapShift (R X) r' (H X) i + tapValue (R X) v i) := by
  unfold tapValue tapShift
  rw [← sum_add_distrib]
  exact Varies.total (fun y ↦ (hr i y).squares.times (hh y))

theorem Varies.taps (ha : ∀ i, Varies ℓ x X (fun Y ↦ A Y i) (a' i))
    (hr : ∀ i y, Varies ℓ x X (fun Y ↦ R Y i y) (r' i y))
    (hh : ∀ y, Varies ℓ x X (fun Y ↦ H Y y) (v y)) (y : J) :
    Varies ℓ x X (fun Y ↦ tapAction (A Y) (R Y) (H Y) y)
      (tapForce (A X) a' (R X) r' (H X) y + tapAction (A X) (R X) v y) := by
  unfold tapAction tapForce
  rw [← sum_add_distrib]
  refine Varies.total (fun i ↦ ?_)
  rw [add_assoc,← mul_add]
  exact ((ha i).times (hr i y)).squares.times (Varies.label hr hh i)

theorem Varies.laplacian (P : J → J → ℝ)
    (hh : ∀ y, Varies ℓ x X (fun Y ↦ H Y y) (v y)) (y : J) :
    Varies ℓ x X (fun Y ↦ networkL P (H Y) y) (networkL P v y) := by
  unfold networkL
  refine Varies.total fun z ↦ ?_
  simpa only [zero_mul,zero_add] using
    (Varies.fixed (P y z)).times ((hh y).minus (hh z))

theorem tap_variation [DecidableEq J] (n : ∀ Y, TapNet P f (A Y) (R Y))
    (ha : ∀ i, Varies ℓ x X (fun Y ↦ A Y i) (a' i))
    (hr : ∀ i y, Varies ℓ x X (fun Y ↦ R Y i y) (r' i y))
    (hh : ∀ y, Varies ℓ x X (fun Y ↦ nodeValue P f (A Y) (R Y) y) (v y)) :
    absorber (P-tapMatrix (A X) (R X)) (f+intake (A X) (R X)) v =
      -tapForce (A X) a' (R X) r' (nodeValue P f (A X) (R X)) := by
  let G := fun Y ↦ nodeValue P f (A Y) (R Y)
  funext y
  have hh' : ∀ z, Varies ℓ x X (fun Y ↦ G Y z) (v z) := hh
  have he := (((Varies.fixed (f y)).times ((Varies.fixed 1).minus (hh' y))).minus
    (Varies.taps ha hr hh' y)).equal (funext fun Y ↦ (n Y).imbalance y)
    (Varies.laplacian P hh' y)
  rw [tap_absorber (n X).mass,Pi.neg_apply]
  change _ = -tapForce (A X) a' (R X) r' (G X) y
  linarith only [he]

end CoulombBEC
