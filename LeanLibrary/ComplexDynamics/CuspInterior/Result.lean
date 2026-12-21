module

public import LeanLibrary.ComplexDynamics.CuspInterior.Identification

/-! CuspInterior — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspInterior

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

open LeanLibrary.BasinTransit

open LeanLibrary.IncomingBasin LeanLibrary.ExteriorLogarithm LeanLibrary.InteriorRooms
open LeanLibrary.TrappedReturn

/-- The incoming coordinate exists exactly in the interior of the
filled Julia set of z²+1/4. -/
theorem full_domain : (∃ s, incoming w s) ↔ w ∈ interior (filled (1/4)) := by
  rw [interior_basin,incoming_iff]

theorem next_visit (h : Visits t k w) (hi : w ∈ interior (filled (1/4))) :
    ∃ s, incoming w s ∧ Visits t (k+1) (trace (t+s)) := by
  obtain ⟨s,hs⟩ := full_domain.mpr hi
  exact ⟨s,hs,h.step hs⟩

theorem limit_stays (hu : Tendsto u atTop (𝓝 t)) (h : Visits t k w)
    (hh : Tendsto (fun n => 2^(k*(n+1)) * parameterHeight (sample u n)) atTop (𝓝 0)) :
    w ∈ filled (1/4) :=
  potential_zero.mp (by linarith [tendsto_nhds_unique (potential_limit hu h) hh])

theorem all_visits (hu : Tendsto u atTop (𝓝 t)) (h : Visits t k w)
    (hh : ∀ᶠ n in atTop, sample u n ∈ mandelbrotSet) : w ∈ filled (1/4) := by
  apply limit_stays hu h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hh] with n hn
  rw [(height_membership _).mpr hn,mul_zero]

theorem alternative (hu : Tendsto u atTop (𝓝 t)) (h : Visits t k w)
    (hh : ∀ᶠ n in atTop, sample u n ∈ mandelbrotSet) :
    w ∈ frontier (filled (1/4)) ∨
      ∃ s, incoming w s ∧ Visits t (k+1) (trace (t+s)) ∧ trace (t+s) ∈ filled (1/4) := by
  by_cases hi : w ∈ interior (filled (1/4))
  · obtain ⟨s,hs,hv⟩ := next_visit h hi
    exact Or.inr ⟨s,hs,hv,all_visits hu hv hh⟩
  exact Or.inl ⟨subset_closure (all_visits hu h hh),hi⟩

end LeanLibrary.CuspInterior
