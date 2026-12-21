module

public import LeanLibrary.ComplexDynamics.HornRamification.Chain

/-! HornRamification — Range. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornRamification

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}


open LeanLibrary.TransitTranslation LeanLibrary.TransitBounds LeanLibrary.CriticalShot
open LeanLibrary.TransitEnds LeanLibrary.TransitStrip
open LeanLibrary.RealPassage LeanLibrary.LogarithmicRotation
open scoped ComplexConjugate
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
open LeanLibrary.QuadraticShot
variable {R : ℝ}

open LeanLibrary.HornNormalization

open LeanLibrary.AbelSeam

open LeanLibrary.HornContinuation

theorem reaches_value (hw : w ∈ basin) (he : w ∈ closure (range trace)) : w ∈ range trace := by
  obtain ⟨b,hb,hb'⟩ := LavaursAccess.confinement hw
  obtain ⟨_,hy,t,rfl⟩ := mem_closure_iff_nhds.mp he _ (ball_mem_nhds _ hb)
  let U := trace ⁻¹' ball w b
  let V := connectedComponentIn U t
  have ht : t ∈ U := hy
  have hs : V ⊆ U := connectedComponentIn_subset _ _
  have hv : IsOpen V := (isOpen_ball.preimage continuous_trace).connectedComponentIn
  obtain ⟨C,hC⟩ := hb' V isPreconnected_connectedComponentIn (fun _ hx => hs hx)
  have hc : IsCompact (closure V) :=
    (isCompact_closedBall (0:ℂ) C).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ hx => mem_closedBall_zero_iff.mpr (hC _ hx)) isClosed_closedBall)
  have hi : ball w b ⊆ trace '' V := by
    refine isPreconnected_ball.subset_of_closure_inter_subset (trace_open _ hv)
      ⟨_,hy,t,mem_connectedComponentIn ht,rfl⟩ ?_
    rintro y ⟨h,h'⟩
    obtain ⟨z,hz,rfl⟩ := closure_minimal (image_mono (subset_closure (s := V)))
      (hc.image continuous_trace).isClosed h
    exact ⟨z,closure_component ht ⟨hz,h'⟩,rfl⟩
  exact image_subset_range _ _ (hi (mem_ball_self hb))

theorem covers_disk : ball (0:ℂ) (1/2) ⊆ range trace := by
  have hb : trace I ∈ basin := HornNormalization.domain (Or.inl (by simp))
  obtain ⟨k,hk⟩ := hb
  have hh := (CuspInterior.petal (trace I) k).mp hk
  rw [TransitEnds.iterate] at hh
  exact isPreconnected_ball.subset_of_closure_inter_subset trace_open.isOpen_range
    ⟨trace (I+k),mem_ball_zero_iff.mpr hh,mem_range_self _⟩ fun _ h =>
    reaches_value (LavaursFibers.disk_in h.2) h.1

theorem hits_critical : ∃ t ∈ region, trace t = 0 := by
  obtain ⟨t,ht⟩ := covers_disk (mem_ball_self (by norm_num))
  exact ⟨t,show trace t ∈ basin by rw [ht]; exact incoming_iff.mp ⟨_,origin⟩,ht⟩

end LeanLibrary.HornRamification
