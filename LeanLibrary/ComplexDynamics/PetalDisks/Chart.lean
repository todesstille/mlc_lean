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

theorem step_near {h : ℂ → ℂ} {z : ℂ} {R : ℝ} (hs : ‖stepVec h z‖ ≤ 4 * ‖z‖^2)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) R) : ‖stepChart h z u - z‖ ≤ 4*R*‖z‖^2 := by
  -- BEGIN PROOF
  rw [stepChart, add_sub_cancel_left, norm_mul]
  calc
    _ ≤ (4 * ‖z‖^2) * R := by gcongr; exact (mem_ball_zero_iff.mp hu).le
    _ = 4*R*‖z‖^2 := by ring
  -- END PROOF

end LeanLibrary.PetalDisks
