module

public import CoulombBEC.LabelBound

/-!
# Removing the kinetic energies of any set of labelled particles simultaneously
-/

@[expose] public section
noncomputable section
open Filter Finset Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f : Amp N} {s : Finset (Config N)}

theorem OnCore.moved (hf : OnCore s f) (u : Config N) :
    OnCore (s.image (fun x ↦ x - u)) (move u f) := by
  intro x hx
  exact hf (x + u) (fun he ↦ hx (mem_image.mpr ⟨x + u,he,add_sub_cancel_right _ _⟩))

theorem kinetic_recenter (ℓ : ℝ) (k : Fin N) (hf : OnCore s f) (c : Wave) :
    kinetic ℓ (move (kick k (recenter c)) (measured ℓ 1 k f c)) = trialEnergy s ℓ k f c := by
  rw [kinetic,← (Equiv.subRight (kick k (recenter c))).tsum_eq]
  simp only [Equiv.subRight_apply,move,sub_add_cancel]
  exact tsum_eq_sum fun x hx ↦ by simp [hf.measured ℓ 1 k c x hx]

theorem label_recenter (ℓ : ℝ) {j k : Fin N} (h : j ≠ k) (p : Wave) (f : Amp N) :
    labelKinetic ℓ j (move (kick k p) f) = labelKinetic ℓ j f := by
  rw [labelKinetic,← (Equiv.subRight (kick k p)).tsum_eq]
  simp [move,h,labelKinetic]

theorem OnCore.label_average (hf : OnCore s f) (hℓ : 0 < ℓ) (i k : Fin N) :
    HasSum (fun c ↦ labelKinetic ℓ i (CoulombBEC.measured ℓ 1 k f c))
      (partitionZ ℓ 1 * labelKinetic ℓ i f) := by
  have he {g : Amp N} (hg : OnCore s g) :
      labelKinetic ℓ i g = ∑ x ∈ s, energy ℓ (x i) * g x ^ 2 :=
    tsum_eq_sum fun x hx ↦ by simp [hg x hx]
  simp only [he (hf.measured ℓ 1 k _),he hf,CoulombBEC.measured,mul_pow,mul_sum]
  convert (hasSum_sum (s := s) (fun x _ ↦
    ((packet_mass hℓ one_pos (x k)).mul_left (energy ℓ (x i))).mul_right (f x ^ 2))) using 1
  · funext c
    refine sum_congr rfl fun x _ ↦ ?_
    ring
  · refine sum_congr rfl fun x _ ↦ ?_
    ring

variable {b : Box} {E : ℝ} {ψ : Amp b.N}

theorem Bottom.tag_core (h : Bottom b E) (hl : 1 ≤ b.side) (I : Finset (Fin b.N))
    {s : Finset (Config b.N)} (hf : OnCore s ψ) :
    ∑ i ∈ I, labelKinetic b.side i ψ ≤
      form b.side ψ - (E - I.card * (packetCost + 1/2)) * mass ψ := by
  induction I using Finset.induction_on generalizing s ψ with
  | empty =>
    simpa [sub_nonneg] using h ψ (hf.domain b.side)
  | @insert k I hk ih =>
    let g := measured b.side 1 k ψ
    let a := E - I.card * (packetCost + 1/2)
    obtain ⟨K,hK,hK'⟩ := hf.trial_average hl k
    have hv := hf.interaction_sum b.side_pos one_pos k
    have hm := (hf.mass_average b.side_pos k).mul_left a
    have hd := hasSum_sum (s := I) (fun i _ ↦ hf.label_average b.side_pos i k)
    have hu (c : Wave) : (∑ i ∈ I, labelKinetic b.side i (g c)) + a * mass (g c) ≤
        trialEnergy s b.side k ψ c + interaction (green b.side) (g c) (g c) := by
      have hg := hf.measured b.side 1 k c
      have ht := ih (hg.moved (kick k (recenter c)))
      have ht' (i : Fin b.N) (hi : i ∈ I) :
          labelKinetic b.side i (move (kick k (recenter c)) (g c)) =
          labelKinetic b.side i (g c) :=
        label_recenter _ (ne_of_mem_of_not_mem hi hk) _ _
      rw [form,kinetic_recenter _ _ hf,interaction_move,sub_self,move_zero,
        ← dot_self,dot_move,sub_self,move_zero,dot_self,sum_congr rfl ht'] at ht
      exact le_sub_iff_add_le.mp ht
    have he := (hd.add hm).summable.tsum_le_tsum hu (hK.add hv).summable
    rw [(hd.add hm).tsum_eq,(hK.add hv).tsum_eq,← mul_sum] at he
    have hz := partitionZ_pos b.side_pos one_pos
    have ha := mul_le_mul_of_nonneg_left (hf.measured_le b.side_pos zero_le_one k) hz.le
    apply (mul_le_mul_iff_right₀ hz).mp
    rw [sum_insert hk,card_insert_of_notMem hk,Nat.cast_add,Nat.cast_one,form]
    unfold a at he
    linarith only [he,ha,hK']

theorem Bottom.tags (h : Bottom b E) (hl : 1 ≤ b.side) (hf : Domain b.side ψ)
    (I : Finset (Fin b.N)) :
    ∑ i ∈ I, labelKinetic b.side i ψ ≤
      shiftForm b.side E ψ ψ + I.card * (packetCost + 1/2) * mass ψ := by
  have hm := core_mass hf
  have ht := (core_form_limit b.side_pos hf).sub
    (hm.const_mul (E - I.card * (packetCost + 1/2)))
  have hs : Tendsto (fun n ↦ ∑ i ∈ I, labelKinetic b.side i (testCut b.side n ψ)) atTop
      (𝓝 (∑ i ∈ I, labelKinetic b.side i ψ)) :=
    tendsto_finsetSum _ fun i _ ↦ core_squares b.side ψ (hf.label_kinetic i).summable
  rw [shiftForm_diag]
  exact (le_of_tendsto_of_tendsto hs ht (Eventually.of_forall fun n ↦
    h.tag_core hl I (testCut_core b.side_pos ψ n))).trans_eq (by ring)

end CoulombBEC
