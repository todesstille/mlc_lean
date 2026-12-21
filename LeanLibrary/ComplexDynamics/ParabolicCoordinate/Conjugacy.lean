module

public import LeanLibrary.ComplexDynamics.ParabolicCoordinate.Defs

public section

namespace LeanLibrary.ParabolicCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics

theorem infinity_conjugacy {h : ℂ → ℂ} (hh : h ∈ baseClass) (z : ℂ) :
    infinityMap h (transit h z) = transit h (h z) := by
  -- BEGIN PROOF
  rw [infinityMap, transit_involution hh]
  -- END PROOF

end LeanLibrary.ParabolicCoordinate
