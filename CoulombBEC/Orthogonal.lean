module

public import CoulombBEC.Eigen

/-!
# Orthonormal eigenfamilies and compact energy sublevels
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ B : ℝ} {u : ℕ → Amp N} {f g : Amp N}

theorem dot_limit (hℓ : 0 < ℓ) (hd : ∀ n, Domain ℓ (u n)) (hm : ∀ n, mass (u n) = 1)
    (hk : ∀ n, kinetic ℓ (u n) ≤ B) (ht : Tendsto u atTop (𝓝 f))
    (hg : Domain ℓ g) (hn : mass g = 1) :
    Tendsto (fun n ↦ dot g (u n)) atTop (𝓝 (dot g f)) := by
  classical
  have hf := (kinetic_limit hd (fun n ↦ (hm n).le) hk ht).1
  have hx := tendsto_pi_nhds.mp ht
  simp_rw [dot_eq]
  refine series_tight (fun x ↦ (hx x).const_mul (g x))
    (fun n ↦ product_summable hg.1 (hd n).1) (product_summable hg.1 hf.1) ?_
  intro ε hε
  obtain ⟨s, hs⟩ := corr_tight hℓ hd (fun n ↦ (hm n).le) hk 0 ε hε
  obtain ⟨t, ht'⟩ := corr_tight hℓ (u := fun _ ↦ g) (fun _ ↦ hg) (fun _ ↦ hn.le)
    (fun _ ↦ le_rfl) 0 ε hε
  refine ⟨s ∪ t, fun a ha n ↦ ?_⟩
  have h1 := hs a (disjoint_union_right.mp ha).1 n
  have h2 := ht' a (disjoint_union_right.mp ha).2 0
  simp only [add_zero, ← sq, abs_pow, sq_abs] at h1 h2
  have he := sum_le_sum (s := a) fun x _ ↦ abs_product_bound (g x) (u n x)
  rw [← mul_sum, sum_add_distrib] at he
  linarith

variable {b : Box} {S : Set (Amp b.N)}

theorem complete_exists (b : Box) : ∃ S, Complete b S := by
  apply zorn_subset {S | Family b S}
  intro c hc hchain
  refine ⟨⋃₀ c, ⟨?_, (Set.pairwise_sUnion hchain.directedOn).mpr
    fun s hs ↦ (show Family b s from hc hs).2⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
  intro f hf
  obtain ⟨s, hs, hfs⟩ := Set.mem_sUnion.mp hf
  exact (show Family b s from hc hs).1 f hfs

theorem Complete.exhausted (hc : Complete b S) {ψ : Amp b.N}
    (he : Eigen b (form b.side ψ) ψ) (hh : ∀ f ∈ S, dot ψ f = 0) : False := by
  have hin : Family b (insert ψ S) := by
    refine ⟨?_, ?_⟩
    · rintro f (rfl | hf)
      · exact he
      exact hc.1.1 _ hf
    rintro x (rfl | hx) y (rfl | hy) hne
    · exact (hne rfl).elim
    · exact hh _ hy
    · rw [dot_swap]; exact hh _ hx
    exact hc.1.2 hx hy hne
  have hm : ψ ∈ S := hc.2 hin (Set.subset_insert ψ S) (Set.mem_insert ψ S)
  have h0 := hh ψ hm
  rw [dot_self, he.2.2.1] at h0
  norm_num at h0

theorem Family.eigen (h : Family b S) (i : S) : Eigen b (form b.side i.val) i.val :=
  h.1 _ i.property

theorem Family.orth (h : Family b S) {i j : S} (hne : i ≠ j) : dot i.val j.val = 0 :=
  h.2 i.property j.property (fun he ↦ hne (Subtype.ext he))

theorem Family.finite (h : Family b S) (M : ℝ) : {i : S | form b.side i.val ≤ M}.Finite := by
  by_contra hin
  let e := Set.Infinite.natEmbedding _ hin
  let v := fun n ↦ (e n).val
  let w := fun n ↦ (v n).val
  have hd (n : ℕ) : Domain b.side (w n) := (h.eigen (v n)).1
  have hm (n : ℕ) : mass (w n) = 1 := (h.eigen (v n)).2.2.1
  have hk (n : ℕ) : kinetic b.side (w n) ≤ 2 * (M + lowerCost b.side b.N) := by
    have hh := coercive b.side_pos b.num_pos (hd n)
    have hb : form b.side (w n) ≤ M := (e n).property
    rw [hm n] at hh
    linarith [kinetic_nonneg b.side (w n)]
  obtain ⟨ψ, σ, hσ, ht⟩ := point_subseq hd hm
  have hds := fun n ↦ hd (σ n)
  have hms := fun n ↦ hm (σ n)
  have hks := fun n ↦ hk (σ n)
  have hp := (kinetic_limit hds (fun n ↦ (hms n).le) hks ht).1
  have hn := mass_limit b.side_pos hds hms hks ht
  have hh (k : ℕ) : dot (w k) ψ = 0 := by
    refine tendsto_nhds_unique (dot_limit b.side_pos hds hms hks ht (hd k) (hm k))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop k)] with n hn'
    exact (h.orth (i := v k) (j := v (σ n))
      (fun he ↦ hn'.ne (e.injective (Subtype.ext he)))).symm
  have h0 := dot_limit b.side_pos hds hms hks ht hp hn
  have he : dot ψ ψ = 0 := tendsto_nhds_unique h0 (tendsto_const_nhds.congr
    fun n ↦ by rw [dot_swap]; exact (hh (σ n)).symm)
  rw [dot_self, hn] at he
  norm_num at he

def lowSet (h : Family b S) (M : ℝ) := (h.finite M).toFinset

@[simp] theorem mem_lowSet (h : Family b S) (M : ℝ) (i : S) :
    i ∈ lowSet h M ↔ form b.side i.val ≤ M := by simp [lowSet]

end CoulombBEC
