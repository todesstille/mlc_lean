module

public import LeanLibrary.ComplexDynamics.InfiniteSatelliteMarks.Defs

public section

namespace LeanLibrary.InfiniteSatelliteMarks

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
open LeanLibrary.SatelliteTower
open LeanLibrary.DecreasingContinua

theorem marks_inside {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
    (S : ∀ i, LevelSector p H θ r i) (i : ℕ) {K : Set ℂ}
    (hi : K ⊆ mandelbrotSet ∩ sectorOpen S i) : MarksOn S i K := by
  -- BEGIN PROOF
  have ho : K ⊆ sectorOpen S i := hi.trans inter_subset_right
  have hins : K ⊆ insert (r i) (sectorOpen S i) :=
    fun d hd => mem_insert_of_mem _ (ho hd)
  let B := (S i).data.branch
  refine ⟨B.analytic.mono hins, B.multiplier.mono hins, ?_, ?_, ?_⟩
  · exact fun d hd => B.exactPeriod d (hins hd)
  · exact fun d hd => (S i).data.portrait d ⟨(hi hd).1, subset_closure (ho hd)⟩
  · exact fun d hd => B.repelling d (ho hd)
  -- END PROOF

end LeanLibrary.InfiniteSatelliteMarks
