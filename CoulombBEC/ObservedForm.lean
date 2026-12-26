module

public import CoulombBEC.WavePairing

/-!
# Exact Dirichlet form on a real Fourier polynomial times the physical ground
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {b : Box} {ψ g f : Amp b.N} {F U V : FieldFn b.N} {dU dV : Axis b.N → FieldFn b.N}

theorem Ground.jet_extend (h : Ground b ψ) (hF : RealWave F ψ)
    (hf : Domain b.side f) (hd : ∀ a, Continuous (dU a))
    (base : ∀ v : Config b.N,
      shiftForm b.side (form b.side ψ) f (move v ψ) =
        ∑ a, pairing F (dU a) (fun X ↦ (component b.side v a:ℂ) * character (-v) X))
    (hv : Observable b.side V dV) (hg : RealWave (fun X ↦ V X * F X) g) :
    shiftForm b.side (form b.side ψ) f g = ∑ a, pairing F (dU a) (dV a) := by
  induction hv generalizing g with
  | phase v => rw [hg.unique (hF.move v),base]
  | scale r ht ih =>
    obtain ⟨w,_,hw⟩ := ht.real_wave h.1 hF
    rw [hg.unique (hw.mul_scale r),shiftForm_mul,ih hw,mul_sum]
    exact sum_congr rfl fun a _ ↦ (pairing_scale _ _ _ _).symm
  | add ht hs ih ik =>
    obtain ⟨w,hw,hw'⟩ := ht.real_wave h.1 hF
    obtain ⟨z,hz,hz'⟩ := hs.real_wave h.1 hF
    rw [hg.unique (hw'.mul_add hz'),shiftForm_add b.side_pos hf hw hz,
      ih hw',ik hz',← sum_add_distrib]
    exact sum_congr rfl fun a _ ↦ (pairing_add hF.lp (hd a) (ht.cont.2 a) (hs.cont.2 a)).symm

theorem Ground.jet_phase (h : Ground b ψ) (hF : RealWave F ψ) (u v : Config b.N) :
    shiftForm b.side (form b.side ψ) (move u ψ) (move v ψ) =
    ∑ a, pairing F (fun X ↦ (component b.side u a:ℂ) * character (-u) X)
      (fun X ↦ (component b.side v a:ℂ) * character (-v) X) := by
  have hh := RealWave.pairing_eq (U := fun X ↦ character (-u) X)
    (V := fun X ↦ character (-v) X) hF.lp (character _).continuous (character _).continuous
    (h.1.move u) (h.1.move v) (hF.move u) (hF.move v)
  rw [h.move_form,sum_mul,← hh]
  refine sum_congr rfl fun a _ ↦ ?_
  conv_rhs => rw [pairing_scale,pairing_swap,pairing_scale,pairing_swap]
  ring

theorem Ground.observed_form (h : Ground b ψ) (hF : RealWave F ψ)
    (hu : Observable b.side U dU) (hv : Observable b.side V dV)
    (hf : RealWave (fun X ↦ U X * F X) f) (hg : RealWave (fun X ↦ V X * F X) g) :
    shiftForm b.side (form b.side ψ) f g = ∑ a, pairing F (dU a) (dV a) := by
  obtain ⟨u,hd,hx⟩ := hu.real_wave h.1 hF
  have hf' : Domain b.side f := (hx.unique hf) ▸ hd
  refine h.jet_extend hF hf' hu.cont.2 (fun v ↦ ?_) hv hg
  rw [shiftForm_swap]
  refine (h.jet_extend hF (h.1.move v)
    (Observable.phase (ℓ := b.side) v).cont.2 (h.jet_phase hF v) hu hf).trans ?_
  exact sum_congr rfl fun a _ ↦ pairing_swap ..

end CoulombBEC
