module

public import LeanLibrary.ComplexDynamics.HornRamification.Range

/-! HornRamification — Result. -/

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

/-- The domain of the projected map, including the parabolic end. -/
def projected := insert (0:ℂ) (turn '' region)

theorem disk : ball (0:ℂ) 1 ⊆ projected := by
  intro z hz
  by_cases hn : z = 0
  · exact Or.inl hn
  · have hh := high_sheet (a := 0) hn (by simpa using mem_ball_zero_iff.mp hz)
    exact Or.inr ⟨_,HornNormalization.domain (Or.inl hh),projects hn⟩

theorem projected_open : IsOpen projected := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z (rfl|⟨t,ht,rfl⟩)
  · exact mem_of_superset (ball_mem_nhds _ one_pos) disk
  · have hn : deriv turn t ≠ 0 := by
      rw [(AbelSeam.turn_deriv t).deriv]
      exact mul_ne_zero kappa_size.2.2 (Complex.exp_ne_zero _)
    rw [← (turn_jet.1 _ (mem_univ t)).hasStrictDerivAt.map_nhds_eq hn]
    change turn ⁻¹' projected ∈ 𝓝 t
    exact mem_of_superset (region_open.mem_nhds ht) fun z hz =>
      show turn z ∈ projected from Or.inr (mem_image_of_mem _ hz)

theorem projected_analytic : AnalyticOnNhd ℂ renorm projected := by
  apply DifferentiableOn.analyticOnNhd _ projected_open
  rintro z (rfl|⟨t,ht,rfl⟩)
  · exact multiplier.differentiableAt.differentiableWithinAt
  · exact (HornContinuation.regular ht).differentiableWithinAt

theorem only_value (hz : z ∈ projected) (hd : deriv renorm z = 0) : renorm z = 1 := by
  rcases hz with rfl|⟨t,ht,rfl⟩
  · rw [multiplier.deriv] at hd
    exact (one_ne_zero hd).elim
  rw [semiconjugacy ht]
  by_contra he
  exact horn_free ht he ((critical_projection ht).mp hd)

/-- Kapiamba (v1), Proposition 4.2(b), the critical-value assertion.
No degree or global covering assertion is used. -/
theorem critical_values :
    renorm '' {z ∈ projected | deriv renorm z = 0} = {1} := by
  apply Subset.antisymm
  · rintro _ ⟨z,⟨hz,hd⟩,rfl⟩
    exact only_value hz hd
  refine singleton_subset_iff.mpr ?_
  obtain ⟨s,hs,hh⟩ := hits_critical
  have hd := (critical_lift hs).mpr (Or.inl ⟨0,hh⟩)
  exact ⟨turn s,⟨Or.inr (mem_image_of_mem _ hs),(critical_projection hs).mpr hd⟩,
    only_value (Or.inr (mem_image_of_mem _ hs)) ((critical_projection hs).mpr hd)⟩

end LeanLibrary.HornRamification
