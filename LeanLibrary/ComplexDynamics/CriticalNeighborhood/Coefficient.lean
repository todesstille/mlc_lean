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

theorem quad_argument {z : ℂ} (hz : ‖z‖ ≤ 4/27) : ‖(27/16:ℂ)*z‖ ≤ 1/4 := by
  -- BEGIN PROOF
  rw [norm_mul, norm_div]
  norm_num [Complex.norm_natCast]
  linarith
  -- END PROOF

end LeanLibrary.CriticalNeighborhood
