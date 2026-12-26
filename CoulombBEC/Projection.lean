module

public import CoulombBEC.Orthogonal

/-!
# Finite spectral projections in the symmetric form domain
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

section
variable {N : ℕ} {S : Set (Amp N)}

def project (s : Finset S) (f : Amp N) := ∑ i ∈ s, dot i.val f • i.val

def Perp (s : Finset S) (f : Amp N) : Prop := ∀ i ∈ s, dot i.val f = 0

end

variable {b : Box} {S : Set (Amp b.N)} {f g : Amp b.N} {s : Finset S}

theorem Family.domain (h : Family b S) (s : Finset S) (f : Amp b.N) :
    Domain b.side (project s f) :=
  Domain.sum _ fun i _ ↦ (h.eigen i).1.scalar _

theorem Family.boson (h : Family b S) (s : Finset S) (f : Amp b.N) :
    Boson (project s f) :=
  Boson.sum _ fun i _ ↦ (h.eigen i).2.1.scalar _

theorem Family.on_project (h : Family b S) (f : Amp b.N) (i : S) (hi : i ∈ s) :
    dot i.val (project s f) = dot i.val f := by
  rw [project, dot_sum _ (h.eigen i).1 (fun j _ ↦ (h.eigen j).1.scalar _),
    sum_eq_single i]
  · rw [dot_mul, dot_self, (h.eigen i).2.2.1, mul_one]
  · intro j _ hji
    rw [dot_mul, h.orth hji.symm, mul_zero]
  exact fun hni ↦ (hni hi).elim

theorem Family.residual (h : Family b S) (s : Finset S) (hf : Domain b.side f) :
    Perp s (f - project s f) := by
  intro i hi
  rw [dot_sub (h.eigen i).1 hf (h.domain _ _), h.on_project _ _ hi, sub_self]

theorem Family.project_dot (h : Family b S) (s : Finset S) (f : Amp b.N)
    (hg : Domain b.side g) :
    dot (project s f) g = ∑ i ∈ s, dot i.val f * dot i.val g := by
  rw [dot_swap, project, dot_sum _ hg (fun i _ ↦ (h.eigen i).1.scalar _)]
  exact sum_congr rfl fun i _ ↦ by rw [dot_mul, dot_swap g i.val]

theorem Family.project_mass (h : Family b S) (s : Finset S) (f : Amp b.N) :
    mass (project s f) = ∑ i ∈ s, dot i.val f ^ 2 := by
  rw [← dot_self, h.project_dot s f (h.domain _ _)]
  exact sum_congr rfl fun i hi ↦ by rw [h.on_project _ _ hi, sq]

theorem Family.mass_residual (h : Family b S) (s : Finset S) (hf : Domain b.side f) :
    mass (f - project s f) = mass f - ∑ i ∈ s, dot i.val f ^ 2 := by
  rw [mass_sub hf (h.domain _ _), dot_swap, h.project_dot _ _ hf, h.project_mass]
  simp only [← sq]
  ring

theorem Family.project_form (h : Family b S) (s : Finset S) (f : Amp b.N)
    (hg : Domain b.side g) (hb : Boson g) (E : ℝ) :
    shiftForm b.side E (project s f) g =
      ∑ i ∈ s, dot i.val f * ((form b.side i.val - E) * dot i.val g) := by
  rw [shiftForm_swap, project,
    shiftForm_sum _ b.side_pos hg (fun i _ ↦ (h.eigen i).1.scalar _)]
  exact sum_congr rfl fun i _ ↦ by
    rw [shiftForm_mul, shiftForm_swap, (h.eigen i).pairing E g hg hb]

theorem Family.perp_form (h : Family b S) (f : Amp b.N) (hg : Domain b.side g)
    (hb : Boson g) (ho : Perp s g) (E : ℝ) :
    shiftForm b.side E (project s f) g = 0 := by
  rw [h.project_form _ _ hg hb]
  exact sum_eq_zero fun i hi ↦ by rw [ho i hi, mul_zero, mul_zero]

theorem Family.project_energy (h : Family b S) (s : Finset S) (f : Amp b.N) (E : ℝ) :
    shiftForm b.side E (project s f) (project s f) =
      ∑ i ∈ s, (form b.side i.val - E) * dot i.val f ^ 2 := by
  rw [h.project_form _ _ (h.domain _ _) (h.boson _ _)]
  exact sum_congr rfl fun i hi ↦ by rw [h.on_project _ _ hi]; ring

theorem Family.energy_residual (h : Family b S) (s : Finset S)
    (hf : Domain b.side f) (hb : Boson f) (E : ℝ) :
    shiftForm b.side E (f - project s f) (f - project s f) =
      shiftForm b.side E f f - ∑ i ∈ s, (form b.side i.val - E) * dot i.val f ^ 2 := by
  have hd := h.domain s f
  have he := h.perp_form f (hf.sub hd) (hb.sub (h.boson _ _)) (h.residual s hf) E
  rw [shiftForm_sub b.side_pos (hf.sub hd) hf hd, shiftForm_swap _ _ _ (project s f),
    he, sub_zero, shiftForm_swap, shiftForm_sub b.side_pos hf hf hd,
    shiftForm_swap _ _ f (project s f), h.project_form s f hf hb]
  congr 1
  exact sum_congr rfl fun i _ ↦ by ring

end CoulombBEC
