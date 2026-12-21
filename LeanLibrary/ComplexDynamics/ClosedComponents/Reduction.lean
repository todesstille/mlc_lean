module

public import LeanLibrary.ComplexDynamics.ClosedComponents.Defs

public section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

theorem neutral_minimal {p : ℕ} {c z : ℂ} (h : NeutralReturn p c z) :
    0 < minimalPeriod (quadraticMap c) z ∧ minimalPeriod (quadraticMap c) z ≤ p ∧
    ‖value (minimalPeriod (quadraticMap c) z) (c,z)‖ = 1 := by
  -- BEGIN PROOF
  have hf : IsPeriodicPt (quadraticMap c) p z := h.fixed
  have hd := hf.minimalPeriod_pos h.pos
  have hle := hf.minimalPeriod_le h.pos
  let d := minimalPeriod (quadraticMap c) z
  have hpow : value p (c, z) = value d (c, z) ^ (p / d) :=
    (period_power hd hf.minimalPeriod_dvd iterate_minimalPeriod).2
  have hnorm : ‖value d (c, z)‖ ^ (p / d) = 1 := by rw [← norm_pow, ← hpow, h.unit]
  have hquot : 0 < p / d := Nat.div_pos hle hd
  refine ⟨hd, hle, (pow_left_inj₀ (norm_nonneg _) zero_le_one hquot.ne').mp ?_⟩
  simpa only [one_pow] using hnorm
  -- END PROOF

end LeanLibrary.ClosedComponents
