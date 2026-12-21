module

public import LeanLibrary.ComplexDynamics.HighUniformization.Escape
public import LeanLibrary.ComplexDynamics.HighUniformization.Forward
public import LeanLibrary.ComplexDynamics.HighUniformization.Radius
public import LeanLibrary.ComplexDynamics.HighUniformization.Root
public import LeanLibrary.ComplexDynamics.HighUniformization.Signs
public import LeanLibrary.ComplexDynamics.HighUniformization.Large
public import LeanLibrary.ComplexDynamics.HighUniformization.Induction

public section
noncomputable section

namespace LeanLibrary.HighUniformization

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

variable {c w : ℂ} {g : ℂ → ℂ}

theorem high_preimage (h : HighSeries c g) (hw : w ∈ aboveCritical c)
    (hi : quadraticMap c w ∈ highPoint c g '' puncturedBall) :
    w ∈ highPoint c g '' puncturedBall := by
  obtain ⟨u,hu,he⟩ := hi
  have hh := (above_forward hw).2
  rw [← he,high_potential h hu] at hh
  obtain ⟨z,hz,hs⟩ := high_root hu.2 (less_than_radius hu.2 hh)
  exact both_preimages h hz (by rw [hs,he])

theorem high_surjective (h : HighSeries c g) :
    SurjOn (highPoint c g) puncturedBall (aboveCritical c) :=
  fun _ hw => descend_above hw (fun _ hx => (above_forward hx).1)
    (fun _ hx => high_preimage h hx) (high_eventual (pole_chart h).2 (above_escapes hw))

theorem high_bijection (c : ℂ) :
    BijOn (highPoint c (basinSeries c)) puncturedBall (aboveCritical c) :=
  ⟨high_maps (basin_series c),high_injective (basin_series c),high_surjective (basin_series c)⟩

end LeanLibrary.HighUniformization
