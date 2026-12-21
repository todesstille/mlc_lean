module

public import LeanLibrary.ComplexDynamics.ReturnMembership.Test
public import LeanLibrary.ComplexDynamics.ReturnMembership.Move
public import LeanLibrary.ComplexDynamics.ReturnMembership.Chart
public import LeanLibrary.ComplexDynamics.ReturnMembership.Unique

public section
noncomputable section

namespace LeanLibrary.ReturnMembership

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
open LeanLibrary.MovingReturnBoundary
open LeanLibrary.SectorExterior LeanLibrary.ParameterRayCuts LeanLibrary.NestedWakes
open LeanLibrary.ExteriorWitness
open LeanLibrary.SectorCoordinates
open LeanLibrary.WindowTransport
open LeanLibrary.ReturnBoundary LeanLibrary.ProperComponent
open LeanLibrary.DiskRadical

theorem stable_membership {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ} {Z : ℂ → ℂ}
    (h : MarkedReturn c a b m x y U) (ha : ContinuousAt Z c) (hn : Z c ∉ frontier U) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ v w : ℂ, ∀ V : Set ℂ, MarkedReturn d a b m v w V →
      Z d ∉ frontier V ∧ (Z d ∈ closure V ↔ Z c ∈ closure U) := by
  obtain ⟨w,hw,K,hk,hc,hd,hi,he⟩ := exterior_buffer h hn
  obtain ⟨z,hz,rfl⟩ := select_coordinate h.gap.landing.parameter hw
  have hh := (replace_by_exterior h hc hd (mem_of_mem_nhds hi) (mem_of_mem_nhds he)).2
  filter_upwards [buffer_transfer h hk hd hz ha hi he] with d ht
  intro v t V k
  exact transfer_label (Z := Z) h k hz hh
    (replace_by_exterior k hc (ht.2.2 _ _ _ k) ht.1 ht.2.1)

end LeanLibrary.ReturnMembership
