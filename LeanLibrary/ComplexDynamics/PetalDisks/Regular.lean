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

theorem step_ne {h : ℂ → ℂ} (hh : h ∈ baseClass) {z : ℂ} (hz : z ∈ petal) :
    stepVec h z ≠ 0 := by
  -- BEGIN PROOF
  intro he
  have he' : h z = z := sub_eq_zero.mp he
  have hb := base_advance hh hz
  rw [he'] at hb
  linarith
  -- END PROOF

end LeanLibrary.PetalDisks
