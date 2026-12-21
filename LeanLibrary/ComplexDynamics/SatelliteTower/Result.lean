module

public import LeanLibrary.ComplexDynamics.SatelliteTower.Positive
public import LeanLibrary.ComplexDynamics.SatelliteTower.Increasing
public import LeanLibrary.ComplexDynamics.SatelliteTower.Choose
public import LeanLibrary.ComplexDynamics.SatelliteTower.Distinct
public import LeanLibrary.ComplexDynamics.SatelliteTower.Contact
public import LeanLibrary.ComplexDynamics.SatelliteTower.Step
public import LeanLibrary.ComplexDynamics.SatelliteTower.Transitive

public section
noncomputable section

namespace LeanLibrary.SatelliteTower

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteRootData
open LeanLibrary.CharacteristicPair LeanLibrary.NeutralChords LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods LeanLibrary.ChildInWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.SatelliteWakeMark LeanLibrary.DynamicalRays
open LeanLibrary.SatelliteSector
open LeanLibrary.NestedWakes

variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}

theorem tower_exists (h : SatelliteChain p H θ r) :
    Nonempty (∀ i, LevelSector p H θ r i) :=
  ⟨fun i => Classical.choice (select_sector h i (all_positive h i))⟩

theorem tower_nesting (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    {i j : ℕ} (hij : i < j) : closure (sectorOpen S j) ⊆ sectorOpen S i := by
  have hi := separate_roots S (all_strict h (all_positive h))
  exact nested_closures (W := sectorOpen S)
    (fun k => next_closure S k (next_root_inside h S hi k)) hij

theorem deeper_body (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    {i j : ℕ} (hij : i < j) : sectorBody S j ⊆ mandelbrotSet ∩ sectorOpen S i :=
  fun _ hz => ⟨hz.1,tower_nesting h S hij hz.2⟩

end LeanLibrary.SatelliteTower
