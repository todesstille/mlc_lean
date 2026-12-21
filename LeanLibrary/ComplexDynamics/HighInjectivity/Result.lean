module

public import LeanLibrary.ComplexDynamics.HighInjectivity.Scale
public import LeanLibrary.ComplexDynamics.HighInjectivity.Pole
public import LeanLibrary.ComplexDynamics.HighInjectivity.Even
public import LeanLibrary.ComplexDynamics.HighInjectivity.Odd
public import LeanLibrary.ComplexDynamics.HighInjectivity.Unique
public import LeanLibrary.ComplexDynamics.HighInjectivity.Pull
public import LeanLibrary.ComplexDynamics.HighInjectivity.Descend

public section
noncomputable section

namespace LeanLibrary.HighInjectivity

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

variable {c z w : ℂ} {g : ℂ → ℂ}

theorem negative_high (h : HighSeries c g) (hz : z ∈ puncturedBall) :
    highPoint c g (-z) = -highPoint c g z :=
  high_odd (even_analytic h.analytic (local_high_even h) (fun {_} => neg_unit)) hz

theorem high_injective (h : HighSeries c g) : InjOn (highPoint c g) puncturedBall := by
  intro z hz w hw he
  have hp (n : ℕ) : highPoint c g (highIter c n z) = highPoint c g (highIter c n w) := by
    rw [← high_iterate h hz n, ← high_iterate h hw n, he]
  obtain ⟨n,hn⟩ := equal_late (c := c) (pole_chart h).1 hz hw (fun i => by
    rw [← pole_scale c g, ← pole_scale c g, hp i])
  exact back_to_start (fun i => high_pull h (step_domain c hz i)
    (step_domain c hw i) (negative_high h (step_domain c hw i)) (hp i)) hn

end LeanLibrary.HighInjectivity
