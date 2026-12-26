module

public import CoulombBEC.ForceBound
public import CoulombBEC.ForceLimit

/-!
# A quantitative approximation of the tapered force by a single density mode
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {P : ℝ} {p : Wave}

def forceDifference (b : Box) (P : ℝ) (p : Wave) (ψ : Amp b.N) :=
  smoothForce b P p ψ - densityMode p ψ

def forceError (d P t : ℝ) :=
  2 * (t/P^2)^2 + 780 * t * electricCost (2*P) / d

theorem forceDifference_eq (b : Box) (hP : 0 < P) (hp : p ≠ 0)
    (hu : energy b.side p ≤ P^2) (ψ : Amp b.N) :
    forceDifference b P p ψ = smoothRest b P p ψ +
      (-(energy b.side p / P^2)) • densityMode p ψ := by
  have he : 0 ≤ 1 - energy b.side p / P^2 :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr hu)
  rw [forceDifference,force_split b hP hp,forceTaper,max_eq_right he]
  ext x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Ground.force_regular (h : Ground b ψ) (hP : 0 < P) (hp : p ≠ 0)
    (hu : energy b.side p ≤ P^2) :
    Domain b.side (forceDifference b P p ψ) ∧ Boson (forceDifference b P p ψ) := by
  rw [forceDifference_eq b hP hp hu]
  exact ⟨(h.1.smoothRest P p).add ((h.1.density p).scalar _),
    (h.2.1.smoothRest P p).add ((h.2.1.density p).scalar _)⟩

theorem Ground.linear_force (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hp : p ≠ 0) (hP : 0 < P) (hu : energy b.side p ≤ P^2) :
    shiftForm b.side (form b.side ψ) (forceDifference b P p ψ) (forceDifference b P p ψ) ≤
      b.N * energy b.side p * forceError b.density P (energy b.side p) := by
  let a := energy b.side p / P^2
  have hx := h.1.smoothRest P p
  have hy := h.1.density p
  have hm := h.bottom.nonneg (hx.add (hy.scalar a))
  rw [shiftForm_square b.side_pos hy hx,signed_fsum h.eigen (Or.inl h.even)] at hm
  rw [forceDifference_eq b hP hp hu,shiftForm_square b.side_pos hy hx,
    signed_fsum h.eigen (Or.inl h.even)]
  have he := h.smooth_rest_bound hl hd hp hP hu
  have hh : (b.N:ℝ) * energy b.side p * forceError b.density P (energy b.side p) =
      2 * a^2 * (b.N * energy b.side p) +
      780 * energy b.side p ^ 2 * b.volume * electricCost (2*P) := by
    have hd' := b.density_pos
    unfold a forceError
    rw [b.number]
    field_simp
  rw [hh]
  unfold a at *
  linarith only [hm,he]

end CoulombBEC
