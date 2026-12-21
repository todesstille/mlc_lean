module

public import LeanLibrary.ComplexDynamics.Schleicher.Periodic

/-! Periodic separation is invariant under every tuning in the
quadratic family. This statement concerns two points in the same full copy. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.CompactSides LeanLibrary.FiniteFrontierTests LeanLibrary.ParameterRayCuts
open LeanLibrary.MandelbrotConnected LeanLibrary.Tuning

variable {x y z u v r s : ℂ} {B U M : Set ℂ}
open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterHeight LeanLibrary.ParameterLevels
open LeanLibrary.ParameterContinuity LeanLibrary.ExternalUniformization LeanLibrary.DiskRadical
open LeanLibrary.GreenContinuity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.CharacteristicGap LeanLibrary.PeriodicParameterPair LeanLibrary.WakeSeparation
open LeanLibrary.ParabolicRoots LeanLibrary.ExternalUniformization LeanLibrary.MovingRayTurn
open LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting LeanLibrary.FourRayReturn
variable {P Q R : Root} {α β γ δ : ℝ} {a b c d w : ℂ} {m n : ℕ}
open LeanLibrary.GapComponent LeanLibrary.OrbitCut LeanLibrary.FiniteRayCuts LeanLibrary.SectorCoordinates
open LeanLibrary.GapParameters LeanLibrary.TwoWakeSides LeanLibrary.NeutralChords
open LeanLibrary.TrappedReturn LeanLibrary.ReturnLocus LeanLibrary.MilnorGeometry
open LeanLibrary.RayExceptions LeanLibrary.ParabolicAccessPeriod LeanLibrary.CommonParameterTip
open LeanLibrary.ParameterFibers LeanLibrary.PeriodicLanding LeanLibrary.RationalLanding

private theorem on_copy (P : Root) (x : mandelbrotSet) : (P.onM x:ℂ) ∈ P.locus := by
  rw [← P.range_onM]
  exact ⟨x,rfl⟩

theorem on_side (h : P ≠ cusp) (x : mandelbrotSet)
    (hx : (P.onM x:ℂ) ≠ P.point) : (P.onM x:ℂ) ∈ side h := by
  have hc := on_copy P x
  rw [P.locus_eq (frame h).wake] at hc
  have hb := (return_locus_compact (frame h).wake).2.1 hc
  rw [wake_formula (frame h).wake] at hb
  exact (hb.resolve_left hx).2

/-- A periodic separator of two points in the copy must have a
strict extension of the prefix as its root. -/
theorem separator_prefix (h : P ≠ cusp) (g : Q ≠ cusp) (x y : mandelbrotSet)
    (hs : Opposite g (P.onM x) (P.onM y)) : ∃ R : Root, R ≠ cusp ∧ P.tune R = Q := by
  have hq : Q.point ∈ P.locus := by
    by_contra hn
    have hh := (P.locus_connected.isPreconnected.subset_connectedComponentIn
      (on_copy P x) (fun z hz => off_wall (frame g).wake (P.locus_subset hz)
        (fun he => hn (he ▸ hz)))) (on_copy P y)
    exact hs.2.2 ((component_test (frame g).wake (P.onM x).2 (P.onM y).2 hs.1 hs.2.1).mp hh)
  rw [P.locus_eq (frame h).wake,← Root.prefix_iff h] at hq
  obtain ⟨R,hr⟩ := hq
  refine ⟨R,?_,hr⟩
  rintro rfl
  rw [tune_cusp] at hr
  subst Q
  exact hs.2.2 (iff_of_true (on_side h x hs.1) (on_side h y hs.2.1))

theorem tune_opposite (h : P ≠ cusp) (g : Q ≠ cusp) (x y : mandelbrotSet) :
    Opposite (nonunit_tune h Q) (P.onM x) (P.onM y) ↔ Opposite g x y := by
  unfold Opposite
  simp only [ne_eq,onM_root_iff,tune_side h g]

/-- The two-way transfer of periodic ray pairs in Schleicher,
math/9902156, proof of Corollary 3.2, for the Mandelbrot set. -/
theorem periodic_tuning (P : Root) (x y : mandelbrotSet) :
    PeriodicCut (P.onM x) (P.onM y) ↔ PeriodicCut x y := by
  by_cases h : P = cusp
  · rw [h,onM_unit]; rfl
  rw [periodic_iff (P.onM x).2 (P.onM y).2,periodic_iff x.2 y.2]
  constructor
  · rintro ⟨R,g,hs⟩
    obtain ⟨Q,hq,rfl⟩ := separator_prefix h g x y hs
    exact ⟨Q,hq,(tune_opposite h hq x y).mp hs⟩
  · rintro ⟨Q,g,hs⟩
    exact ⟨_,_,(tune_opposite h g x y).mpr hs⟩

def periodicFiber (x : ℂ) := {y ∈ mandelbrotSet | ¬ PeriodicCut x y}

theorem fiber_subset_periodic (hx : x ∈ mandelbrotSet) : fiber x ⊆ periodicFiber x :=
  fun _ hy => ⟨hy.1,fun h => hy.2 (h.separates hx hy.1)⟩

/-- This is equality on the whole copy, before controlling points of
the ambient fiber that might lie outside it. -/
theorem periodic_inter_copy (P : Root) (x : mandelbrotSet) :
    periodicFiber (P.onM x) ∩ P.locus =
      {z | ∃ y : mandelbrotSet, (y:ℂ) ∈ periodicFiber x ∧ (P.onM y:ℂ) = z} := by
  ext z
  constructor
  · rintro ⟨⟨_,hs⟩,hz⟩
    rw [← P.range_onM] at hz
    obtain ⟨y,rfl⟩ := hz
    exact ⟨y,⟨y.2,mt (periodic_tuning P x y).mpr hs⟩,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨⟨(P.onM y).2,mt (periodic_tuning P x y).mp hy.2⟩,on_copy P y⟩

end LeanLibrary.Schleicher
