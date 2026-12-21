module

public import LeanLibrary.ComplexDynamics.HighStability.Defs

public section

namespace LeanLibrary.HighStability

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization

theorem joint_from_sequences {f : ℂ → ℂ → ℂ}
    (hs : ∀ {b a : ℕ → ℂ} {c z : ℂ}, Tendsto b atTop (𝓝 c) → Tendsto a atTop (𝓝 z) → z ∈ unitBall →
      Tendsto (fun n => f (b n) (a n)) atTop (𝓝 (f c z))) :
    ∀ p : ℂ × ℂ, p.2 ∈ unitBall → ContinuousAt (fun q : ℂ × ℂ => f q.1 q.2) p := by
  -- BEGIN PROOF
  intro p hp
  rw [ContinuousAt, tendsto_iff_seq_tendsto]
  intro q hq
  exact hs (continuous_fst.continuousAt.tendsto.comp hq)
    (continuous_snd.continuousAt.tendsto.comp hq) hp
  -- END PROOF

end LeanLibrary.HighStability
