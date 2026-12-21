module

public import LeanLibrary.ComplexDynamics.MovingReturnBoundary.Outer
public import LeanLibrary.ComplexDynamics.MovingReturnBoundary.Regular
public import LeanLibrary.ComplexDynamics.MovingReturnBoundary.Inner
public import LeanLibrary.ComplexDynamics.MovingReturnBoundary.Frontier
public import LeanLibrary.ComplexDynamics.MovingReturnBoundary.Combine

public section
noncomputable section

namespace LeanLibrary.MovingReturnBoundary

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.RegularRayLift
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.RayAvoidance
open LeanLibrary.ClosedRay LeanLibrary.CharacteristicGap LeanLibrary.InnerDirections LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn LeanLibrary.GapParameters LeanLibrary.AngularWindows LeanLibrary.QuadraticDegree

theorem boundary_motion {c x y : ℂ} {a b : ℝ} {m : ℕ} {U K : Set ℂ}
    (h : MarkedReturn c a b m x y U) (hk : IsCompact K) (hn : Disjoint K (frontier U)) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ v w : ℂ, ∀ V : Set ℂ, MarkedReturn d a b m v w V →
      Disjoint K (frontier V) := by
  obtain ⟨hl,hr⟩ := outer_control h
  obtain ⟨ha,hb⟩ := inner_control h (inner_regular h) hl hr
  have hc := h.gap.landing.parameter
  rw [ends_frontier h] at hn
  have he := four_avoid hk hn (ray_avoids hc (direction_norm _) hl)
    (ray_avoids hc (direction_norm _) hr) (ray_avoids hc (direction_norm _) ha)
    (ray_avoids hc (direction_norm _) hb)
  filter_upwards [he] with d hd
  intro v w V h'
  rw [ends_frontier h']
  exact hd _ _ _ h'

end LeanLibrary.MovingReturnBoundary
