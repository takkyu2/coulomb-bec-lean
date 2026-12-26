module

public import CoulombBEC.FoldyUpper
public import CoulombBEC.Averaged

/-!
# Unconditional finite-density response estimates from the point-charge Hamiltonian
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)} {δ : ℝ}

theorem uniform_static (h : Ground b ψ) (hℓ : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (m : ℕ) (hl : 0 < δ) (hu : δ ≤ 1) :
    (∑' p, |excess b ψ p|) / b.volume ≤ staticCost b.density δ (foldyError b.density m) := by
  rw [div_le_iff₀' b.vol_pos]
  exact weighted_static h hd hl hu (foldy_upper h hℓ m)

theorem uniform_spread (h : Ground b ψ) (hc : Complete b S) (hℓ : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (m : ℕ) (hl : 0 < δ) (hu : δ ≤ 1) :
    Summable (fun p ↦ spread b ψ p S / peak b.side p ^ 3) ∧
    (∑' p, spread b ψ p S / peak b.side p ^ 3) / b.volume ≤
      averageCost b.density δ (foldyError b.density m) := by
  rw [div_le_iff₀' b.vol_pos]
  exact averaged_spread h hc hd hl hu (foldy_upper h hℓ m)

theorem individual_spread (h : Ground b ψ) (hc : Complete b S) (hℓ : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (m : ℕ) (hl : 0 < δ) (hu : δ ≤ 1) (p : Wave) :
    spread b ψ p S ≤ peak b.side p ^ 3 *
      (b.volume * averageCost b.density δ (foldyError b.density m)) := by
  obtain ⟨hs, he⟩ := averaged_spread h hc hd hl hu (foldy_upper h hℓ m)
  rw [← div_le_iff₀' (pow_pos (peak_pos b.side p) 3)]
  exact (hs.le_tsum p (fun q _ ↦ div_nonneg (spread_nonneg b ψ q S)
    (pow_pos (peak_pos b.side q) 3).le)).trans he

end CoulombBEC
