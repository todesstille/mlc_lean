module

public import LeanLibrary.ComplexDynamics.FixedCoordinateComparison.Defs

public section

namespace LeanLibrary.FixedCoordinateComparison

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
open LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance
open LeanLibrary.LiftBounds
open LeanLibrary.QuadraticDisplacement
open LeanLibrary.PeriodDrift

theorem horizontal_theta {w : ℂ} {D : ℝ} (hd : D < |w.im|) (a : ℝ) : w ∈ theta a D := by
  -- BEGIN PROOF
  have ho : IsOpen {z : ℂ | D < |z.im|} :=
    isOpen_lt continuous_const Complex.continuous_im.abs
  apply interior_maximal _ ho hd
  intro z hz hmem
  obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
  have hb := Complex.abs_im_le_norm (z - (n : ℂ)/a)
  have he : (((n : ℂ)/a)).im = 0 := by simp [Complex.div_im]
  rw [Complex.sub_im, he, sub_zero] at hb
  rw [mem_ball, dist_eq_norm] at hn
  exact (not_lt_of_ge hb) (hn.trans hz)
  -- END PROOF

end LeanLibrary.FixedCoordinateComparison
