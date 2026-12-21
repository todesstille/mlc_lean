module

public import LeanLibrary.ComplexDynamics.PetalDisks.Defs

public section

namespace LeanLibrary.PetalDisks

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
open LeanLibrary.CriticalNeighborhood LeanLibrary.AbelContinuation
open LeanLibrary.CriticalFatou

theorem eventually_deep (R : ℝ) : ∀ᶠ n in atTop, deepEnough R n := by
  -- BEGIN PROOF
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2000000 + 64 * R))
  -- END PROOF

end LeanLibrary.PetalDisks
