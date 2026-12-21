module

public import LeanLibrary.ComplexDynamics.TerminalParameters.Access

/-! TerminalParameters — Result. -/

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

/-- Two disjoint connected terminal families, with no labelling of the
signs and no choice of the integer lift, exhaust the periodic tails. -/
theorem both {B : Set ℂ} {e : ℂ}
    (hp : Parabolic q c) (hq : 1 < q) (hu : periodicDirection n u) (hn : 0 < n)
    (hs : IsPreconnected A) (hc : ∀ z ∈ A, captured u z)
    (hd : d ∈ A) (hx : c ∈ closure A)
    (hs' : IsPreconnected B) (hc' : ∀ z ∈ B, captured u z)
    (he : e ∈ B) (hx' : c ∈ closure B) (hab : Disjoint A B) :
    parameterAccess c = {paramPhase d,paramPhase e} ∧
    ∀ v ∈ parameterAccess c, ∀ t ∈ Ioc 0 (min (parameterHeight d) (parameterHeight e)),
      parameterRay v t ∈ A ∪ B := by
  obtain ⟨hl,ha⟩ := tail hp hu hn hs hc hd hx
  obtain ⟨hr,hb⟩ := tail hp hu hn hs' hc' he hx'
  have h : paramPhase d ≠ paramPhase e := by
    intro h
    have hh := lt_min (phase_inverse (hc d hd).escape).2.1 (phase_inverse (hc' e he).escape).2.1
    have h₁ := ha _ ⟨hh,min_le_left _ _⟩
    rw [h] at h₁
    exact disjoint_left.mp hab h₁ (hb _ ⟨hh,min_le_right _ _⟩)
  have hk := (periodic_parameter_pair hp hq).1
  have heq : parameterAccess c = {paramPhase d,paramPhase e} :=
    (Set.eq_of_subset_of_ncard_le (insert_subset hl (singleton_subset_iff.mpr hr))
      (by rw [hk,ncard_pair h]) (finite_of_ncard_ne_zero (by rw [hk];decide))).symm
  refine ⟨heq,?_⟩
  rw [heq]
  intro v hv t ht
  simp only [mem_insert_iff,mem_singleton_iff] at hv
  rcases hv with rfl|rfl
  · exact Or.inl (ha _ ⟨ht.1,ht.2.trans (min_le_left _ _)⟩)
  exact Or.inr (hb _ ⟨ht.1,ht.2.trans (min_le_right _ _)⟩)

end LeanLibrary.TerminalParameters
