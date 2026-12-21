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

theorem funnel_open {h : ℂ → ℂ} (hh : h ∈ baseClass) (ho : IsOpen high) : IsOpen (funnel h) := by
  -- BEGIN PROOF
  refine isOpen_iff_mem_nhds.mpr ?_
  intro z hz
  have hb : z ∈ ball (0 : ℂ) (1 / 2) := ball_subset_ball (by norm_num) hz.1
  have hc := ((base_data hh).analytic z hb).continuousAt
  exact inter_mem (isOpen_ball.mem_nhds hz.1) (hc.preimage_mem_nhds (ho.mem_nhds hz.2))
  -- END PROOF

end LeanLibrary.CriticalNeighborhood
