module

public import LeanLibrary.ComplexDynamics.TerminalParameters.Phases

/-! TerminalParameters — Access. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalParameters

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}

variable {G : ℕ → E → ℂ} {y : E}

open LeanLibrary.RayDescent LeanLibrary.PrimaryRayPeriod
variable {i j : ℕ} {v : ℂ}


open LeanLibrary.RayClock LeanLibrary.ClosedParameters LeanLibrary.FiniteRayCuts
open LeanLibrary.Tuning.CriticalRay LeanLibrary.PeriodicParameterPair
open LeanLibrary.ParabolicRoots LeanLibrary.PeriodicParameterLanding
open LeanLibrary.MandelbrotUniformization LeanLibrary.Tuning
variable {A : Set ℂ} {d : ℂ}

open LeanLibrary.CriticalCoordinate

/-- At a parabolic endpoint the eventual period gives a genuine periodic access.
Every sufficiently low height already occurs in the given set. -/
theorem tail (hp : Parabolic q c) (hu : periodicDirection n u) (hn : 0 < n)
    (hs : IsPreconnected A) (hc : ∀ z ∈ A, captured u z)
    (hd : d ∈ A) (hx : c ∈ closure A) :
    paramPhase d ∈ parameterAccess c ∧
    ∀ t ∈ Ioc 0 (parameterHeight d), parameterRay (paramPhase d) t ∈ A := by
  obtain ⟨v,hv,hl⟩ := LeanLibrary.ParabolicAccessPeriod.formal_parameter_ray hp
  have hm := tip_member hv.1.1 hl
  have h₀ := (height_membership c).mpr hm
  obtain ⟨i,j,hij⟩ := (hc d hd).phase hu.1
  have he : squareIter (i+n) (paramPhase d) = squareIter i (paramPhase d) := by
    rw [square_comp,hij,← power_add,add_comm n,power_add,hu.2]
  have hw := (phase_inverse (hc d hd).escape).1
  have hh := fun {z : ℂ} (hz : z ∈ A) => phase_constant hs hu.1 hc hd hz
  constructor
  · obtain ⟨e,hl⟩ := (cuts hw hn he).lands _ (first _)
    have hsub : A ⊆ parameterTrace (paramPhase d) := by
      intro z hz
      rw [← hh hz]
      exact phase_trace (hc z hz).escape
    have hce := trace_closed_inside hw hl hm (closure_mono hsub hx)
    subst e
    exact ParabolicParity.rational_access hp hw hl hn he
  intro t ht
  have hI : IsPreconnected (insert c A) := hs.subset_closure (subset_insert _ _)
    (insert_subset hx subset_closure)
  obtain ⟨z,hz,rfl⟩ := hI.intermediate_value (mem_insert c A) (mem_insert_of_mem c hd)
    continuous_parameter_height.continuousOn
    (show t ∈ Icc (parameterHeight c) (parameterHeight d) from ⟨h₀.trans_le ht.1.le,ht.2⟩)
  have hz' : z ∈ A := (mem_insert_iff.mp hz).resolve_left fun e =>
    ht.1.ne' ((congrArg parameterHeight e).trans h₀)
  rw [← hh hz',(phase_inverse (hc z hz').escape).2.2]
  exact hz'

end LeanLibrary.TerminalParameters
