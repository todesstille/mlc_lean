module

public import LeanLibrary.ComplexDynamics.ParabolicWake.Move
public import LeanLibrary.ComplexDynamics.ParabolicWake.Witness
public import LeanLibrary.ComplexDynamics.ParabolicWake.Closure
public import LeanLibrary.ComplexDynamics.ParabolicWake.Exclude
public import LeanLibrary.ComplexDynamics.ParabolicWake.Root

public section
noncomputable section

namespace LeanLibrary.ParabolicWake

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants
open LeanLibrary.UniformTimeJet
open LeanLibrary.ParabolicSpaceJet
open LeanLibrary.UniformPetalDrift
open LeanLibrary.DriftBarrier
open LeanLibrary.PetalBarrier
open LeanLibrary.MovingBarrier
open LeanLibrary.RayBarrier
open LeanLibrary.ArcBarrier
open LeanLibrary.BackwardHeight
open LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays LeanLibrary.CompactRayArc
open LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ExternalSeries
open LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalEscape LeanLibrary.ClosedRay
open LeanLibrary.PersistentSegment
open LeanLibrary.ParabolicRayMotion
open LeanLibrary.CharacteristicGap LeanLibrary.GapParameters LeanLibrary.GapComponent
open LeanLibrary.CommonParameterTip LeanLibrary.RepellingOrbitTips LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.WakeBoundary
open LeanLibrary.ParameterRays LeanLibrary.RationalLanding LeanLibrary.ParabolicAccessPeriod

theorem wake_at_parabolic {m : ℕ} {a b : ℝ} {c x : ℂ}
    (hc : Parabolic (m+1) c) (hx : UnitTime c x (m+1))
    (h : CharacteristicGap c (seriesAt c) x a b m) : WakeData a b m c := by
  obtain ⟨q,P,Z,hp⟩ := repelling_approach hc hx
  have he := gap_parameters h hp
  obtain ⟨t,ht,hm⟩ := he.exists
  obtain ⟨r,hw⟩ := wake_from_mark h (interior_subset ht) hm
  have hi := h.landing.parameter
  have hd := path_in_closure (P := P) hw hi (real_parameter_limit hp.param hp.base) he
  have hn := neutral_exclusion hw hi h.landing.left.landing hx
  exact (closed_wake_tip hw hd hn).symm ▸ hw

end LeanLibrary.ParabolicWake
