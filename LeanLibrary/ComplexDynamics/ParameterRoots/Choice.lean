module

public import LeanLibrary.ComplexDynamics.ParameterRoots.Defs

public section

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

theorem orbit_root_continuous {n : ℕ} {c : ℂ} (hc : c ∈ escapingParameters)
    (ht : ContinuousAt (orbitProduct n) c) (hs : orbitProduct n c ∈ slitPlane) :
    ContinuousAt (orbitRoot n) c := by
  -- BEGIN PROOF
  have hl := (continuousAt_clog hs).comp ht
  have he : ContinuousAt (fun w => Complex.exp (-Complex.log (orbitProduct n w) / (2 : ℂ)^n)) c :=
    Complex.continuous_exp.continuousAt.comp (hl.neg.div_const _)
  exact (parameter_continuous hc).mul he
  -- END PROOF

end LeanLibrary.ParameterRoots
