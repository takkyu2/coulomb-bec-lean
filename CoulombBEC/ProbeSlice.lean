module

public import CoulombBEC.RestrictedTrace
public import CoulombBEC.MarginalFlow
public import CoulombBEC.HeatWeight

/-!
# Slicing a Fourier probe into one coordinate and the remaining spectator coordinates
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ι : Type*} {N : ℕ} {ℓ : ℝ} {ψ : Amp N}

def coordSet (s : Finset ι) (u : ι → Config N) (k : Fin N) := s.image (fun i ↦ u i k)
def coordSlice (s : Finset ι) (u : ι → Config N) (k : Fin N) (q : Wave) :=
  s.filter fun i ↦ u i k = q

theorem sum_coord (s : Finset ι) (u : ι → Config N) (k : Fin N) {M : Type*}
    [AddCommMonoid M] (g : Wave → ι → M) :
    ∑ q ∈ coordSet s u k, ∑ i ∈ coordSlice s u k q, g q i = ∑ i ∈ s, g (u i k) i := by
  simp only [coordSlice,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_ite_eq,ite_eq_left (show u i k ∈ coordSet s u k from mem_image_of_mem _ hi)]

def sliceProbe (s : Finset ι) (u : ι → Config N) (c : ι → ℝ) (ψ : Amp N)
    (k : Fin N) (q : Wave) :=
  probe (coordSlice s u k q) (fun i ↦ u i - kick k q) c ψ

theorem assemble_probe (s : Finset ι) (u : ι → Config N) (c : ι → ℝ) (ψ : Amp N)
    (k : Fin N) :
    onSites (coordSet s u k) (sliceProbe s u c ψ k) k = probe s u c ψ := by
  ext x
  simp only [onSites,sliceProbe,move,probe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_coord s u k (fun q i ↦ c i * ψ (x + kick k q + (u i - kick k q)))]
  simp only [add_assoc,add_sub_cancel]

theorem slice_inj {s : Finset ι} {u : ι → Config N} (hu : Set.InjOn u ↑s)
    (k : Fin N) (p : Wave) :
    Set.InjOn (fun i ↦ u i - kick k p) ↑(coordSlice s u k p) := by
  intro i hi j hj he
  exact hu (mem_filter.mp hi).1 (mem_filter.mp hj).1 (sub_left_inj.mp he)

theorem slice_carried {s : Finset ι} {u : ι → Config N} {I : Finset (Fin N)} {k : Fin N}
    (hu : ∀ i ∈ s, carried (insert k I) (u i)) (q : Wave)
    (i : ι) (hi : i ∈ coordSlice s u k q) :
    carried I (u i - kick k q) := by
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  intro j hj
  by_cases h : j = k
  · simp [h,he]
  rw [Pi.sub_apply,kick_other h,hu i hi j (by simp [hj,h]),sub_zero]

theorem swap_probe {s : Finset ι} {u : ι → Config N} {I : Finset (Fin N)}
    (hu : ∀ i ∈ s, carried I (u i)) (hb : Boson ψ) (c : ι → ℝ)
    {k j : Fin N} (hk : k ∉ I) (hj : j ∉ I) :
    probe s u c ψ ∘ relabel (Equiv.swap k j) = probe s u c ψ := by
  funext x
  simp only [Function.comp_apply,probe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,move]
  refine sum_congr rfl fun i hi ↦ congrArg (c i * ·) ?_
  have he : relabel (Equiv.swap k j) x + u i = (x + u i) ∘ Equiv.swap k j := by
    funext a
    change x (Equiv.swap k j a) + u i a = x (Equiv.swap k j a) + u i (Equiv.swap k j a)
    by_cases ha : a = k
    · simp [ha,hu i hi k hk,hu i hi j hj]
    by_cases hb : a = j
    · simp [hb,hu i hi k hk,hu i hi j hj]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [he,hb]

theorem sliced_symmetry {s : Finset ι} {u : ι → Config N} {I : Finset (Fin N)}
    {k : Fin N} (hk : k ∉ I) (hu : ∀ i ∈ s, carried (insert k I) (u i)) (hb : Boson ψ)
    (c : ι → ℝ) (j : Fin N) (hj : j ∉ I) :
    onSites (coordSet s u k) (sliceProbe s u c ψ k) j =
      onSites (coordSet s u k) (sliceProbe s u c ψ k) k ∘ relabel (Equiv.swap k j) := by
  funext x
  simp only [Function.comp_apply,onSites,Finset.sum_apply,move]
  refine sum_congr rfl fun q _ ↦ ?_
  have he : relabel (Equiv.swap k j) x + kick k q =
      relabel (Equiv.swap k j) (x + kick j q) := by
    change x ∘ _ + kick k q = x ∘ _ + kick j q ∘ Equiv.swap k j
    rw [← kick_comp (Equiv.swap k j) k q,Equiv.swap_apply_left]
  rw [he]
  exact (congrFun (swap_probe (slice_carried hu q) hb c hk hj) (x + kick j q)).symm

end CoulombBEC
