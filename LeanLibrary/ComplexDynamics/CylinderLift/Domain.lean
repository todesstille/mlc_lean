module

public import LeanLibrary.ComplexDynamics.CylinderLift.Defs

public section

namespace LeanLibrary.CylinderLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation
open LeanLibrary.TwistedDomains LeanLibrary.CylinderProjection
open LeanLibrary.FixedPointFactor
open LeanLibrary.LiftIncrement

theorem lift_domain_open (h : ℂ → ℂ) (a : ℂ) : IsOpen (liftDomain h a) := by
  -- BEGIN PROOF
  have hf : Continuous (factor a) := by
    unfold factor
    exact continuous_const.mul continuous_id |>.cexp
  have hr : IsOpen (regularSet a) := by
    change IsOpen ((factor a) ⁻¹' ({1} : Set ℂ)ᶜ)
    exact isOpen_compl_singleton.preimage hf
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have ht := (tau_analytic a (fixedPt h a) w hw.1).continuousAt
  have hball : IsOpen localDisk := isOpen_ball
  exact inter_mem (hr.mem_nhds hw.1) (ht (hball.mem_nhds hw.2))
  -- END PROOF

end LeanLibrary.CylinderLift
