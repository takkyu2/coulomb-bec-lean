module

public import CoulombBEC.GroundTransform
public import CoulombBEC.TraceDual

/-!
# The exact two-particle gradient of a sampled electric field
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {b : Box} {ψ : Amp b.N}

def pairField (t : Finset Wave) (c : Wave → ℝ) (f : Amp N) (i j : Fin N) :=
  probe t (transfer i j) c f

def waveD (ℓ : ℝ) (a : Fin 3) (c : Wave → ℝ) (p : Wave) := c p * (p a * mesh ℓ)

theorem taggedField_pair (t : Finset Wave) (c : Wave → ℝ) (f : Amp N) (i : Fin N) :
    taggedField t c f i = ∑ j, pairField t c f i j := by
  ext x
  rw [taggedField,onSites,Finset.sum_apply,Finset.sum_apply]
  simp only [modeField,move,density_move,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    pairField,probe,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun p _ ↦ ?_
  simp [transfer,sub_eq_add_neg,add_assoc]

theorem tagged_probe (t : Finset Wave) (c : Wave → ℝ) (f : Amp N) (i : Fin N) :
    taggedField t c f i = probe (univ ×ˢ t) (fun z ↦ transfer i z.1 z.2) (fun z ↦ c z.2) f := by
  rw [taggedField_pair]
  simp only [probe,sum_product,pairField]

theorem transfer_component (ℓ : ℝ) (i j k : Fin N) (a : Fin 3) (p : Wave) :
    component ℓ (transfer i j p) (k,a) =
    (if k = i then p a * mesh ℓ else 0) - (if k = j then p a * mesh ℓ else 0) := by
  rw [transfer,component_sub]
  have he (m : Fin N) : component ℓ (kick m p) (k,a) =
      if k = m then p a * mesh ℓ else 0 := by
    by_cases hm : k = m <;> simp [component,hm]
  rw [he,he]

theorem tagged_derivative (ℓ : ℝ) (t : Finset Wave) (c : Wave → ℝ) (f : Amp N)
    (i k : Fin N) (a : Fin 3) :
    probe (univ ×ˢ t) (fun z ↦ transfer i z.1 z.2)
      (fun z ↦ c z.2 * component ℓ (transfer i z.1 z.2) (k,a)) f =
      (if k = i then taggedField t (waveD ℓ a c) f i else 0) -
      pairField t (waveD ℓ a c) f i k := by
  rw [taggedField_pair]
  simp only [probe,sum_product,pairField,transfer_component,mul_sub,sub_smul,sum_sub_distrib]
  congr 1
  · by_cases h : k = i <;> simp [h,waveD]
  rw [sum_eq_single_of_mem k (mem_univ k)]
  · simp [waveD]
  intro j _ hj
  simp [Ne.symm hj]

theorem mass_difference {f g : Amp N} (hf : Domain ℓ f) (hg : Domain ℓ g) :
    mass (f-g) ≤ 2 * mass f + 2 * mass g := by
  rw [mass_sub hf hg]
  linarith only [show 0 ≤ mass f + 2 * dot f g + mass g from
    (mass_add hf hg) ▸ mass_nonneg (f+g)]

def pairPower (t : Finset Wave) (c : Wave → ℝ) (f : Amp N) :=
  ∑ i, ∑ j, mass (pairField t c f i j)

theorem Domain.tagged {f : Amp N} (hf : Domain ℓ f) (t : Finset Wave) (c : Wave → ℝ)
    (i : Fin N) : Domain ℓ (taggedField t c f i) :=
  sample_domain (fun p _ ↦ (hf.density p).scalar _) i

theorem Ground.field_grad (h : Ground b ψ) (t : Finset Wave) (c : Wave → ℝ) :
    (∑ i, shiftForm b.side (form b.side ψ) (taggedField t c ψ i) (taggedField t c ψ i)) ≤
    ∑ a, (2 * fieldPower t (waveD b.side a c) ψ + 2 * pairPower t (waveD b.side a c) ψ) := by
  have hh (i : Fin b.N) :
      shiftForm b.side (form b.side ψ) (taggedField t c ψ i) (taggedField t c ψ i) ≤
      ∑ a, (2 * mass (taggedField t (waveD b.side a c) ψ i) +
        2 * ∑ k, mass (pairField t (waveD b.side a c) ψ i k)) := by
    rw [tagged_probe,h.probe_form,Fintype.sum_prod_type,sum_comm]
    refine sum_le_sum fun a _ ↦ ?_
    simp only [tagged_derivative]
    let d := waveD b.side a c
    have he : 2 * mass (taggedField t d ψ i) = ∑ k, 2 *
        mass (if k = i then taggedField t d ψ i else 0) := by
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · simp
      intro k _ hk; simp [hk,mass]
    rw [he,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun k _ ↦ mass_difference ?_ (h.1.probe t (transfer i k) d)
    split
    · exact h.1.tagged t d i
    · exact Domain.zero _ _
  refine (sum_le_sum (s := univ) (fun i _ ↦ hh i)).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ by simp only [fieldPower,pairPower,mul_sum,sum_add_distrib]

end CoulombBEC
