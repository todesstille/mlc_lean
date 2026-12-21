module

public import LeanLibrary.ComplexDynamics.DoublingLog.Defs

public section

namespace LeanLibrary.DoublingLog

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar

theorem collar_connected {T : ℝ} (ht : 0 < T)
    (he : ∀ w : ℂ, Complex.exp w ∈ collar T ↔ w ∈ logStrip T) :
    IsConnected (collar T) := by
  -- BEGIN PROOF
  have hc : Convex ℝ (logStrip T) :=
    (convex_halfSpace_re_gt (-T)).inter (convex_halfSpace_re_lt 0)
  have hn : (logStrip T).Nonempty := by
    refine ⟨((-(T / 2) : ℝ) : ℂ), ?_⟩
    change -T < (((-(T / 2) : ℝ) : ℂ)).re ∧ (((-(T / 2) : ℝ) : ℂ)).re < 0
    rw [ofReal_re]
    constructor <;> linarith
  have himage : Complex.exp '' logStrip T = collar T := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (he w).mpr hw
    · intro hz
      have hz₀ : z ≠ 0 := hz.1.2
      have hexp := Complex.exp_log hz₀
      exact ⟨Complex.log z, (he _).mp (hexp.symm ▸ hz), hexp⟩
  rw [← himage]
  exact IsConnected.image ⟨hn, hc.isPreconnected⟩ Complex.exp continuous_exp.continuousOn
  -- END PROOF

end LeanLibrary.DoublingLog
