module

public import LeanLibrary.ComplexDynamics.FiniteReturnFrontier.Range
public import LeanLibrary.ComplexDynamics.FiniteReturnFrontier.Tip
public import LeanLibrary.ComplexDynamics.FiniteReturnFrontier.Interior
public import LeanLibrary.ComplexDynamics.FiniteReturnFrontier.Miss
public import LeanLibrary.ComplexDynamics.FiniteReturnFrontier.Away
public import LeanLibrary.ComplexDynamics.FiniteReturnFrontier.Core

public section
noncomputable section

namespace LeanLibrary.FiniteReturnFrontier

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open LeanLibrary.FourRayReturn LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnMembership
open LeanLibrary.SatelliteWakeMark LeanLibrary.LocalWake LeanLibrary.CriticalVisits
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.FiniteFrontierTests
open LeanLibrary.CriticalReturnTests
open LeanLibrary.CompactSides LeanLibrary.FiniteSeparation LeanLibrary.FiniteCutCore
open LeanLibrary.ParameterRays LeanLibrary.ClosedParameters LeanLibrary.DynamicalRays

variable {a b : ℝ} {m j : ℕ} {r c x y : ℂ} {U : Set ℂ}

theorem finite_return_frontier (h : WakeData a b m r) (j : ℕ) :
    FiniteTest mandelbrotSet (sampleRegion a b m j r) (insert r (collisionSet m j)) := by
  refine ⟨fun _ hz => (sample_body h hz).1,(collisions_finite m j).insert r,?_,?_⟩
  · intro d hd hn
    obtain ⟨hi,ht,he⟩ := off_root hd hn
    exact interior_sample h hi.2 ht he
  · intro d _ hn
    by_cases hc : d ∈ closedWake a b r
    · exact missing_inside h hc hn
    exact missing_outside h hc (sample_body h)

theorem sample_compact (h : WakeData a b m r) (j : ℕ) :
    IsCompact (sampleRegion a b m j r) :=
  test_compact isCompact_mandelbrotSet (finite_return_frontier h j)

theorem core_sample (h : WakeData a b m r) (hc : c ∈ openWake a b r)
    (hk : MarkedReturn c a b m x y U) (hi : returnSample m j c ∈ closure U)
    (hn : returnSample m (j+1) c ≠ x) :
    cutCore mandelbrotSet c ⊆ sampleRegion a b m j r :=
  passes_with_neighborhood isCompact_mandelbrotSet (finite_return_frontier h j)
    (sample_neighborhood h hc hk hi (fun hf => hn (sample_on_frontier hk hf).1))

end LeanLibrary.FiniteReturnFrontier
