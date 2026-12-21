module

public import LeanLibrary.ComplexDynamics.ScaledDisk.Norm
public import LeanLibrary.ComplexDynamics.ScaledDisk.Unit
public import LeanLibrary.ComplexDynamics.ScaledDisk.Seed
public import LeanLibrary.ComplexDynamics.ScaledDisk.Scale
public import LeanLibrary.ComplexDynamics.ScaledDisk.Positive
public import LeanLibrary.ComplexDynamics.ScaledDisk.Pole
public import LeanLibrary.ComplexDynamics.ScaledDisk.Height

public section
noncomputable section

namespace LeanLibrary.ScaledDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity

variable {c z : ℂ}

theorem scaled_disk (c : ℂ) (hz : z ∈ unitBall) : radiusStep c z ∈ unitBall :=
  (step_ball hz (step_norm c z)).1

theorem scaled_punctured (c : ℂ) (hz : z ∈ puncturedBall) : radiusStep c z ∈ puncturedBall :=
  ⟨scaled_disk c hz.1,(step_ball hz.1 (step_norm c z)).2 hz.2⟩

theorem initial_height (c : ℂ) (hz : z ∈ puncturedBall) :
    targetHeight c z ≤ potential c (highPoint c (fun _ => 4) z) := by
  obtain ⟨he,ha,hb⟩ := pole_size c hz
  exact (pole_target hz he).trans (height_lower ha hb)

end LeanLibrary.ScaledDisk
