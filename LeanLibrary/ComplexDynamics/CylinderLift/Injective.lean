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

theorem twisted_local_inj {h : ℂ → ℂ} {a : ℂ} (hi : Input h a) :
    InjOn (twist h (turn a)) localDisk := by
  -- BEGIN PROOF
  change InjOn (twist h (turn a)) (ball 0 (radius / 4))
  apply twist_injective (window_bounds hi.window_mem).1 (univalent_base hi.base)
  intro z hz
  exact ball_subset_ball (by norm_num [radius]) (scaled_local hi.window_mem hz)
  -- END PROOF

end LeanLibrary.CylinderLift
