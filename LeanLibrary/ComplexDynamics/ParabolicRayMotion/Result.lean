module

public import LeanLibrary.ComplexDynamics.ParabolicRayMotion.Base
public import LeanLibrary.ComplexDynamics.ParabolicRayMotion.Nonzero
public import LeanLibrary.ComplexDynamics.ParabolicRayMotion.Scale
public import LeanLibrary.ComplexDynamics.ParabolicRayMotion.Translate
public import LeanLibrary.ComplexDynamics.ParabolicRayMotion.Landing
public import LeanLibrary.ComplexDynamics.ParabolicRayMotion.Pick

public section
noncomputable section

namespace LeanLibrary.ParabolicRayMotion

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

theorem radial_landing {n q : ℕ} {P Z : ℂ → ℂ} {c x u : ℂ}
    (h : RepellingApproach n q c x P Z) (hc : c ∈ mandelbrotSet)
    (hu : periodicDirection n u) (hl : landsAt c u x) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), landsAt (P t) u (Z t) := by
  obtain ⟨A,ha,r,hr,hd⟩ := drift_box h
  obtain ⟨K,_,hk⟩ := moving_barrier h ha hr hd
  obtain ⟨h0,h1,h2⟩ := base_arc_data h hc hu hl
  have he := dyadic_greater h.positive
  obtain ⟨s,hs,hi⟩ := positive_segment h.order ha hr hd he h1 h0 (base_never_zero h hc hu.1 hl) h2 K
  filter_upwards [hk,persistent_segment h hc hu.1 hs hi,real_path_values h] with t hb ht hm
  obtain ⟨hw,hf⟩ := relative_arc (P := P) (Z := Z) (t := t) (interior_subset hm.1) hu
  apply relative_endpoint (P := P) (Z := Z) (t := t) h.positive hm.1 hu
  intro y hy hy'
  obtain ⟨hl',he'⟩ := relative_limit (P := P) (Z := Z) (t := t) hy hy'
  exact barrier_endpoint hw hb hf he hs ht hl' he'

end LeanLibrary.ParabolicRayMotion
