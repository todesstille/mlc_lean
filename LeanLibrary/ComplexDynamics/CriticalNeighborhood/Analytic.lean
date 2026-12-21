module

public import LeanLibrary.ComplexDynamics.CriticalNeighborhood.Defs

public section

namespace LeanLibrary.CriticalNeighborhood

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate
open LeanLibrary.PetalEntry LeanLibrary.CriticalPetal LeanLibrary.CriticalOrbit LeanLibrary.TwistedDomains

theorem funnel_analytic {h : ℂ → ℂ} (hh : h ∈ baseClass) : AnalyticOnNhd ℂ h (funnel h) := by
  -- BEGIN PROOF
  intro z hz
  exact (base_data hh).analytic z (ball_subset_ball (by norm_num) hz.1)
  -- END PROOF

end LeanLibrary.CriticalNeighborhood
