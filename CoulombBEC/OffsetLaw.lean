module

public import CoulombBEC.CountForm

/-!
# Finite offset distributions with a uniform Fourier evaluation cost
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ι : Type} [Fintype ι] {v : ι → Wave} {c : ι → ℝ} {ℓ M K : ℝ} {N : ℕ}

def offsets (v : ι → Wave) := univ.image (fun z : ι × ι ↦ v z.1 - v z.2)

def offsetLaw (v : ι → Wave) (c : ι → ℝ) (p : Wave) :=
  ∑ j, ∑ i, if v i - v j = p then c i * c j else 0

structure Seed (ℓ M K : ℝ) (v : ι → Wave) (c : ι → ℝ) : Prop where
  injective : Function.Injective v
  nn : ∀ i, 0 ≤ c i
  total : ∑ i, c i = 1
  cap : ∀ i, c i ≤ M
  energy : ∀ i j, CoulombBEC.energy ℓ (v i - v j) ≤ K

theorem offset_sum {R : Type*} [AddCommMonoid R] [Module ℝ R] (g : Wave → R) :
    ∑ p ∈ offsets v, offsetLaw v c p • g p =
    ∑ j, ∑ i, (c i * c j) • g (v i - v j) := by
  unfold offsetLaw
  simp only [sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have h : v i - v j ∈ offsets v := mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩
  simp [ite_smul,h]

theorem offset_real (v : ι → Wave) (c : ι → ℝ) (g : Wave → ℝ) :
    ∑ p ∈ offsets v, offsetLaw v c p * g p =
    ∑ j, ∑ i, c i * c j * g (v i - v j) := offset_sum g

theorem Seed.cap_offset (h : Seed ℓ M K v c) (p : Wave) :
    offsetLaw v c p ≤ M := by
  have he : ∑ j, M * c j = M := by rw [← mul_sum,h.total,mul_one]
  refine le_trans ?_ he.le
  refine sum_le_sum fun j _ ↦ ?_
  by_cases hh : ∃ i, v i - v j = p
  · obtain ⟨k,hk⟩ := hh
    rw [sum_eq_single_of_mem k (mem_univ k),ite_eq_left hk]
    · exact mul_le_mul_of_nonneg_right (h.cap k) (h.nn _)
    · intro i _ hi
      exact ite_eq_right (fun h' ↦ hi (h.injective (sub_left_inj.mp (h'.trans hk.symm))))
  · simp only [not_exists] at hh
    rw [sum_eq_zero (fun i _ ↦ ite_eq_right (hh i))]
    exact mul_nonneg ((h.nn j).trans (h.cap j)) (h.nn j)

theorem Seed.balanced (h : Seed ℓ M K v c) (i : Fin N) :
    PacketCentered ℓ (offsets v) (kick i) (offsetLaw v c) := by
  constructor
  · exact fun p _ ↦ sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ by
      split <;> first | exact mul_nonneg (h.nn _) (h.nn _) | exact le_rfl
  · simpa only [mul_one,← sum_mul,h.total,one_mul] using offset_real v c (fun _ ↦ 1)
  · intro a
    rw [offset_real v c (fun p ↦ component ℓ (kick i p) a)]
    have hk (x y) : kick i (x-y) = kick i x - kick i y := by
      simp only [sub_eq_add_neg,kick_add,kick_neg]
    simp only [hk,component_sub,mul_sub,sum_sub_distrib]
    apply sub_eq_zero.mpr
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring

theorem kick_energy (ℓ : ℝ) (i : Fin N) (p : Wave) :
    free ℓ (kick i p) = energy ℓ p := by
  unfold free
  rw [sum_eq_single_of_mem i (mem_univ i),kick_same]
  intro j _ hj
  simp [hj]

theorem Seed.spread (h : Seed ℓ M K v c) (i : Fin N) :
    packetSpread ℓ (offsets v) (kick i) (offsetLaw v c) ≤ K := by
  rw [packetSpread,offset_real v c (fun p ↦ free ℓ (kick i p))]
  simp only [kick_energy]
  refine le_trans (sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (h.energy k j) (mul_nonneg (h.nn k) (h.nn j))) ?_
  simp only [← sum_mul,h.total,one_mul,le_refl]

theorem Seed.cost (h : Seed ℓ M K v c) :
    sampleCost ℓ (offsets v) (offsetLaw v c) ≤ M * (1+K)^2 := by
  have hl (p : Wave) := sum_nonneg (s := univ) fun j _ ↦ sum_nonneg (s := univ)
    fun k _ ↦ show (0:ℝ) ≤ if v k - v j = p then c k * c j else 0 from by
      split <;> first | exact mul_nonneg (h.nn _) (h.nn _) | exact le_rfl
  have ha := (h.balanced (0 : Fin 1)).total
  rw [show M*(1+K)^2 = (∑ p ∈ offsets v, offsetLaw v c p) * (M*(1+K)^2) by
    rw [ha,one_mul],sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨⟨k,j⟩,_,rfl⟩ := mem_image.mp hp
  simp only [profileW,weight,inv_pow,one_div,div_inv_eq_mul,sq (offsetLaw v c _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h.cap_offset _) (pow_le_pow_left₀
    (add_nonneg zero_le_one (energy_nonneg _ _)) (add_le_add_right (h.energy _ _) 1) _)
    (sq_nonneg _) ((h.nn k).trans (h.cap k))) (hl _)

end CoulombBEC
