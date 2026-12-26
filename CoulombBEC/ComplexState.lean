module

public import CoulombBEC.Ground

/-!
# Complex canonical states and their real Fourier components
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace CoulombBEC

variable {N : ℕ} {b : Box}

def embed (f : Amp N) : State N := fun x ↦ (f x : ℂ)

@[simp] theorem real_embed (f : Amp N) : realPart (embed f) = f := rfl
@[simp] theorem imag_embed (f : Amp N) : imagPart (embed f) = 0 := rfl

@[simp] theorem mass_zero (N : ℕ) : mass (0 : Amp N) = 0 := by simp [mass]
@[simp] theorem form_zero (ℓ : ℝ) (N : ℕ) : form ℓ (0 : Amp N) = 0 := by
  simpa using form_scale ℓ (flat N) 0

theorem admissible_embed {f : Amp b.N} (h : Domain b.side f) (hb : Boson f) :
    Admissible b (embed f) := ⟨h, Domain.zero _ _, hb, fun _ _ ↦ rfl⟩

theorem Ground.embed {f : Amp b.N} (h : Ground b f) : ComplexGround b (embed f) := by
  refine ⟨admissible_embed h.1 h.2.1, by simp [complexMass, h.2.2.1], fun φ hφ ↦ ?_⟩
  simp only [complexMass, complexForm, real_embed, imag_embed, form_zero, add_zero, mul_add]
  exact add_le_add (h.2.2.2 _ hφ.1 hφ.2.2.1) (h.2.2.2 _ hφ.2.1 hφ.2.2.2)

theorem complex_ground_exists (b : Box) : ∃ ψ, ComplexGround b ψ := by
  obtain ⟨f, hf⟩ := ground_exists b
  exact ⟨_, hf.embed⟩

theorem ComplexGround.components {ψ : State b.N} (h : ComplexGround b ψ) :
    form b.side (realPart ψ) = complexForm b.side ψ * mass (realPart ψ) ∧
    form b.side (imagPart ψ) = complexForm b.side ψ * mass (imagPart ψ) ∧
    ∀ f : Amp b.N, Domain b.side f → Boson f → complexForm b.side ψ * mass f ≤ form b.side f := by
  have hl (f : Amp b.N) (hd : Domain b.side f) (hb : Boson f) :
      complexForm b.side ψ * mass f ≤ form b.side f := by
    simpa only [complexMass, complexForm, real_embed, imag_embed, form_zero, mass_zero, add_zero]
      using h.2.2 _ (admissible_embed hd hb)
  have hh : complexForm b.side ψ * (mass (realPart ψ) + mass (imagPart ψ)) =
      form b.side (realPart ψ) + form b.side (imagPart ψ) := by
    change complexForm b.side ψ * complexMass ψ = complexForm b.side ψ
    rw [h.2.1, mul_one]
  rw [mul_add] at hh
  have hr := hl _ h.1.1 h.1.2.2.1
  have hi := hl _ h.1.2.1 h.1.2.2.2
  exact ⟨by linarith, by linarith, hl⟩

theorem normalized_minimum {f : Amp b.N} {E : ℝ} (hd : Domain b.side f) (hb : Boson f)
    (h : form b.side f = E * mass f) (hl : ∀ g : Amp b.N, Domain b.side g → Boson g →
      E * mass g ≤ form b.side g) (hf : f ≠ 0) :
    Ground b ((Real.sqrt (mass f))⁻¹ • f) := by
  have hp := hd.mass_pos hf
  let a := (Real.sqrt (mass f))⁻¹
  have ha : a ^ 2 = (mass f)⁻¹ := by rw [show a = _ from rfl, inv_pow, Real.sq_sqrt hp.le]
  refine ⟨hd.scalar a, hb.scalar a, by rw [mass_scale, ha, inv_mul_cancel₀ hp.ne'], ?_⟩
  rw [form_scale, ha, h, mul_left_comm, inv_mul_cancel₀ hp.ne', mul_one]
  exact hl

theorem quadratic_bound {f : Amp b.N} {E M : ℝ} {Q : Amp b.N → ℝ}
    (hd : Domain b.side f) (hb : Boson f) (h : form b.side f = E * mass f)
    (hl : ∀ g : Amp b.N, Domain b.side g → Boson g → E * mass g ≤ form b.side g)
    (hQ : ∀ t g, Q ((t : ℝ) • g) = t ^ 2 * Q g)
    (hM : ∀ g, Ground b g → Q g ≤ M) : Q f ≤ M * mass f := by
  by_cases hf : f = 0
  · simpa [hf] using (hQ 0 f).le
  have hp := hd.mass_pos hf
  have ha := hM _ (normalized_minimum hd hb h hl hf)
  rw [hQ, inv_pow, Real.sq_sqrt hp.le, inv_mul_eq_div] at ha
  exact (div_le_iff₀ hp).mp ha

theorem ComplexGround.bound {ψ : State b.N} (h : ComplexGround b ψ)
    {M : ℝ} {Q : Amp b.N → ℝ}
    (hQ : ∀ t g, Q ((t : ℝ) • g) = t ^ 2 * Q g)
    (hM : ∀ g, Ground b g → Q g ≤ M) :
    Q (realPart ψ) + Q (imagPart ψ) ≤ M := by
  obtain ⟨hr, hi, hl⟩ := h.components
  refine (add_le_add (quadratic_bound h.1.1 h.1.2.2.1 hr hl hQ hM)
    (quadratic_bound h.1.2.1 h.1.2.2.2 hi hl hQ hM)).trans_eq ?_
  rw [← mul_add, ← complexMass, h.2.1, mul_one]

theorem occupation_scale (t : ℝ) (f : Amp N) (k : Wave) :
    occupation (t • f) k = t ^ 2 * occupation f k := by
  rw [occupation, occupation, ← tsum_mul_left]
  exact tsum_congr fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem qZero_scale (t : ℝ) (f : Amp N) : qZero (t • f) = t ^ 2 * qZero f := by
  rw [qZero, qZero, occupation_scale, mul_div_assoc]

theorem complexQ_bounds {ψ : State b.N} (h : ComplexGround b ψ) :
    0 ≤ complexQ ψ ∧ complexQ ψ ≤ 1 := by
  exact ⟨add_nonneg (div_nonneg (occupation_nonneg _ _) b.num_pos.le)
    (div_nonneg (occupation_nonneg _ _) b.num_pos.le),
    h.bound qZero_scale fun _ hf ↦ (qZero_bounds b.num_pos hf.1 hf.2.2.1).2⟩

theorem complex_preliminary_rate {K : ℝ} {ψ : State b.N} (h : ComplexGround b ψ)
    (hK : rowConstant b.side ≤ K) (hd : K ^ 3 ≤ b.density) :
    1 - complexQ ψ ≤ (shellConstant + rowConstant b.side) / (K * mesh b.side ^ 2) := by
  have he := h.bound (Q := fun g ↦ mass g - qZero g)
    (fun t g ↦ by rw [mass_scale, qZero_scale, mul_sub])
    (M := (shellConstant + rowConstant b.side) / (K * mesh b.side ^ 2))
    (fun g hg ↦ by rw [hg.2.2.1]; exact preliminary_rate hg hK hd)
  have hn := h.2.1
  unfold complexMass at hn
  unfold complexQ
  linarith

end CoulombBEC
