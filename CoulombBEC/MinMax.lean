module

public import CoulombBEC.Projection

/-!
# The variational bound on the spectral complement
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {S : Set (Amp b.N)} {s : Finset S} {f g : Amp b.N}

theorem Perp.scalar (hf : Perp s f) (t : ℝ) : Perp s (t • f) := by
  intro i hi
  rw [dot_mul, hf i hi, mul_zero]

theorem Perp.add (h : Family b S) (hf : Perp s f) (hg : Perp s g)
    (hd : Domain b.side f) (hd' : Domain b.side g) : Perp s (f + g) := by
  intro i hi
  rw [dot_add (h.eigen i).1 hd hd', hf i hi, hg i hi, add_zero]

def complementValues (b : Box) {S : Set (Amp b.N)} (s : Finset S) :=
  {e : ℝ | ∃ ψ : Amp b.N, Domain b.side ψ ∧ Boson ψ ∧ mass ψ = 1 ∧ Perp s ψ ∧
    form b.side ψ = e}

theorem complement_bdd (b : Box) {S : Set (Amp b.N)} (s : Finset S) :
    BddBelow (complementValues b s) := by
  apply (form_bddBelow b).mono
  rintro _ ⟨ψ, hd, hb, hm, _, he⟩
  exact ⟨ψ, hd, hb, hm, he⟩

theorem normalize_perp (hd : Domain b.side f) (hb : Boson f) (hp : Perp s f) (hn : f ≠ 0) :
    form b.side f / mass f ∈ complementValues b s := by
  have hm := hd.mass_pos hn
  let a := (Real.sqrt (mass f))⁻¹
  have ha : a ^ 2 = (mass f)⁻¹ := by rw [show a = _ from rfl, inv_pow, Real.sq_sqrt hm.le]
  exact ⟨_, hd.scalar a, hb.scalar a, by rw [mass_scale, ha, inv_mul_cancel₀ hm.ne'],
    hp.scalar a, by rw [form_scale, ha, inv_mul_eq_div]⟩

theorem complement_bound (hd : Domain b.side f) (hb : Boson f) (hp : Perp s f) :
    sInf (complementValues b s) * mass f ≤ form b.side f := by
  by_cases hn : f = 0
  · simp [hn]
  exact (le_div_iff₀ (hd.mass_pos hn)).mp
    (csInf_le (complement_bdd b s) (normalize_perp hd hb hp hn))

theorem Family.minimum (h : Family b S) (hn : (complementValues b s).Nonempty) :
    sInf (complementValues b s) ∈ complementValues b s := by
  obtain ⟨e, he, he', hm⟩ := exists_seq_tendsto_sInf hn (complement_bdd b s)
  change ∀ n, ∃ ψ : Amp b.N, Domain b.side ψ ∧ Boson ψ ∧ mass ψ = 1 ∧ Perp s ψ ∧
    form b.side ψ = e n at hm
  choose u hd hb hmass hp hform using hm
  let B := 2 * (e 0 + lowerCost b.side b.N)
  have hk (n : ℕ) : kinetic b.side (u n) ≤ B := by
    have hh := coercive b.side_pos b.num_pos (hd n)
    rw [hmass n, hform n] at hh
    unfold B
    linarith [he (Nat.zero_le n), kinetic_nonneg b.side (u n)]
  obtain ⟨ψ, σ, hσ, ht⟩ := point_subseq hd hmass
  have hds := fun n ↦ hd (σ n)
  have hms := fun n ↦ hmass (σ n)
  have hks := fun n ↦ hk (σ n)
  have h1 := mass_limit b.side_pos hds hms hks ht
  have hf := (kinetic_limit hds (fun n ↦ (hms n).le) hks ht).1
  have hbf := boson_limit (fun n ↦ hb (σ n)) ht
  have ho : Perp s ψ := by
    intro i hi
    have hi' := h.eigen i
    exact tendsto_nhds_unique (dot_limit b.side_pos hds hms hks ht hi'.1 hi'.2.2.1)
      (tendsto_const_nhds.congr fun n ↦ (hp (σ n) i hi).symm)
  refine ⟨ψ, hf, hbf, h1, ho, le_antisymm ?_ ?_⟩
  · apply form_lsc b.side_pos hds (fun n ↦ (hms n).le) hks ht
    simpa only [Function.comp_def, hform] using he'.comp hσ.tendsto_atTop
  simpa only [h1, mul_one] using complement_bound hf hbf ho

theorem Family.minimum_eigen (h : Family b S) (hn : (complementValues b s).Nonempty) :
    ∃ ψ, Eigen b (sInf (complementValues b s)) ψ ∧ Perp s ψ := by
  obtain ⟨ψ, hd, hb, hm, hp, he⟩ := h.minimum hn
  refine ⟨ψ, ⟨hd, hb, hm, fun φ hφ hbφ ↦ ?_⟩, hp⟩
  have hd' := hφ.sub (h.domain s φ)
  have hb' := hbφ.sub (h.boson s φ)
  have hp' := h.residual s hφ
  let E := sInf (complementValues b s)
  have hz : shiftForm b.side E ψ (φ - project s φ) = 0 := by
    apply variational_zero b.side_pos hd hd'
    · rw [shiftForm_diag, hm, he, mul_one, sub_self]
    intro t
    rw [shiftForm_diag]
    exact sub_nonneg.mpr (complement_bound (hd'.add (hd.scalar t)) (hb'.add (hb.scalar t))
      (Perp.add h hp' (hp.scalar t) hd' (hd.scalar t)))
  rw [shiftForm_sub b.side_pos hd hφ (h.domain _ _),
    shiftForm_swap _ _ ψ (project s φ), h.perp_form φ hd hb hp, sub_zero] at hz
  exact hz

theorem Complete.min_max (hc : Complete b S) (M : ℝ) (hd : Domain b.side f)
    (hb : Boson f) (hp : Perp (lowSet hc.1 M) f) :
    M * mass f ≤ form b.side f := by
  by_contra! hbad
  have hn : f ≠ 0 := by intro he; simp [he] at hbad
  have hm := hd.mass_pos hn
  have he := normalize_perp hd hb hp hn
  have hlt := lt_of_le_of_lt (csInf_le (complement_bdd b _) he) ((div_lt_iff₀ hm).mpr hbad)
  obtain ⟨ψ, hψ, ho⟩ := Family.minimum_eigen hc.1 ⟨_, he⟩
  apply hc.exhausted (ψ := ψ) (by rw [hψ.energy]; exact hψ)
  intro g hg
  let i : S := ⟨g, hg⟩
  by_cases hi : form b.side g ≤ M
  · rw [dot_swap]
    exact ho i ((mem_lowSet hc.1 _ i).mpr hi)
  exact hψ.orthogonal (hc.1.eigen i) (hlt.trans (lt_of_not_ge hi)).ne

end CoulombBEC
