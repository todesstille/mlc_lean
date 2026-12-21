module

public import LeanLibrary.ComplexDynamics.ParameterRoots.Inverse
public import LeanLibrary.ComplexDynamics.ParameterRoots.Power
public import LeanLibrary.ComplexDynamics.ParameterRoots.Correct
public import LeanLibrary.ComplexDynamics.ParameterRoots.Continuity
public import LeanLibrary.ComplexDynamics.ParameterRoots.Choice
public import LeanLibrary.ComplexDynamics.ParameterRoots.Identity
public import LeanLibrary.ComplexDynamics.ParameterRoots.Exclude
public import LeanLibrary.ComplexDynamics.ParameterRoots.Transfer

public section
noncomputable section

namespace LeanLibrary.ParameterRoots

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
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct

theorem root_analytic_at {n : ℕ} {c : ℂ} (hc : c ∈ escapingParameters)
    (hs : orbitProduct n c ∈ slitPlane) : AnalyticAt ℂ (orbitRoot n) c := by
  have ht := product_continuous hc n
  obtain ⟨hu,hv⟩ := nonzero_factors hc (slitPlane_ne_zero hs)
  obtain ⟨ha,hd⟩ := power_derivative (show 0 < (2:ℕ)^n by positivity) hu
  apply undo_analytic (orbit_root_continuous hc ht hs) ha hd
  apply analytic_root_power hv
  filter_upwards [ht (isOpen_slitPlane.mem_nhds hs)] with z hz
  have hn := slitPlane_ne_zero (show orbitProduct n z ∈ slitPlane from hz)
  exact root_identity hn (exp_correction hn n)

end LeanLibrary.ParameterRoots
