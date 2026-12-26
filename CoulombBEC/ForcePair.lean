module

public import CoulombBEC.ForceSupport

/-!
# An exactly symmetric pair representation of the tapered force
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {N : ℕ} {ℓ P : ℝ} {p q : Wave}

def forceModes (b : Box) (P : ℝ) (p : Wave) := ((forceBand b P p).erase 0).erase p

theorem forceModes_flip (hq : q ∈ forceModes b P p) : p-q ∈ forceModes b P p := by
  obtain ⟨hne,hz,h⟩ := (show q ≠ p ∧ q ≠ 0 ∧ q ∈ forceBand b P p by
    simpa only [forceModes,mem_erase] using hq)
  simp only [forceModes,mem_erase]
  exact ⟨fun he ↦ hz (by simpa [he] using (sub_sub_cancel p q).symm),
    sub_ne_zero.mpr hne.symm,band_flip h⟩

theorem forceModes_small (hp : energy b.side p ≤ P^2) :
    underRadius b.side (2*P) (forceModes b P p) := by
  intro q hq
  have he := band_small hp (mem_erase.mp (mem_erase.mp hq).2).2
  nlinarith

abbrev Trio (N : ℕ) := Fin N × Fin N × Wave

def pairsOver (N : ℕ) (t : Finset Wave) : Finset (Trio N) := univ ×ˢ univ ×ˢ t

def pairFreq (p : Wave) (z : Trio N) := transfer z.1 z.2.1 z.2.2 - kick z.1 p

def reversePair (p : Wave) (z : Trio N) : Trio N := (z.2.1,z.1,p-z.2.2)

theorem pairFreq_eq (p : Wave) (z : Trio N) :
    pairFreq p z = kick z.1 (z.2.2-p) + kick z.2.1 (-z.2.2) := by
  unfold pairFreq transfer
  simp only [sub_eq_add_neg,kick_add,kick_neg]
  abel

@[simp] theorem pairFreq_reverse (p : Wave) (z : Trio N) :
    pairFreq p (reversePair p z) = pairFreq p z := by
  simp only [pairFreq_eq,reversePair,show p - z.2.2 - p = - z.2.2 by abel,neg_sub,add_comm]

@[simp] theorem reversePair_twice (p : Wave) (z : Trio N) :
    reversePair p (reversePair p z) = z := by simp [reversePair]

theorem pairFreq_component (ℓ : ℝ) (p : Wave) (z : Trio N) (k : Fin N) (a : Fin 3) :
    component ℓ (pairFreq p z) (k,a) =
    (if z.1 = k then ((z.2.2-p) a:ℝ)*mesh ℓ else 0) +
    (if z.2.1 = k then ((-z.2.2) a:ℝ)*mesh ℓ else 0) := by
  have he (m : Fin N) (q : Wave) : component ℓ (kick m q) (k,a) =
      if m = k then q a * mesh ℓ else 0 := by
    by_cases hm : k = m <;> simp [component,hm,eq_comm]
  rw [pairFreq_eq,component_add,he,he]

theorem reverse_sum {α : Type*} [AddCommMonoid α] {t : Finset Wave}
    (ht : ∀ q ∈ t, p-q ∈ t) (F : Trio N → α) :
    ∑ z ∈ pairsOver N t, F (reversePair p z) = ∑ z ∈ pairsOver N t, F z := by
  have hm (z : Trio N) (hz : z ∈ pairsOver N t) : reversePair p z ∈ pairsOver N t := by
    simp only [pairsOver,mem_product,mem_univ,true_and,reversePair] at hz ⊢
    exact ht _ hz
  exact sum_bij' (fun z _ ↦ reversePair p z) (fun z _ ↦ reversePair p z) hm hm
    (fun z _ ↦ reversePair_twice p z) (fun z _ ↦ reversePair_twice p z) (fun _ _ ↦ rfl)

end CoulombBEC
