module

public import LeanLibrary.ComplexDynamics.TowerBarrier.Two
public import LeanLibrary.ComplexDynamics.Schleicher.Result

/-! TowerBarrier — Cardioid. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TowerBarrier

open LeanLibrary.TraceBarrier LeanLibrary.ChildInWake

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

open LeanLibrary.Schleicher LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting LeanLibrary.HyperbolicComponents
open LeanLibrary.PeriodicParameterPair LeanLibrary.ParabolicRoots LeanLibrary.ReturnLocus
open LeanLibrary.GapParameters LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.CharacteristicGap LeanLibrary.ParabolicAccessPeriod LeanLibrary.TwoWakeSides

/-- Only wakes which have the puncture itself for their root can
contribute a component disjoint from the cardioid. -/
theorem cardioid_two (hc : c ∈ closure mainCardioid) (hf : c ∈ frontier mandelbrotSet) :
    AtMostTwo (mandelbrotSet \ {c}) := by
  let L := closure mainCardioid \ {c}
  let U := {z | z ∈ mandelbrotSet ∧ ∃ (R : Root) (h : R ≠ cusp),
      R.point = c ∧ z ∈ Schleicher.side h}
  have hm : closure mainCardioid ⊆ mandelbrotSet :=
    closure_minimal mainCardioid_subset_mandelbrotSet isClosed_mandelbrotSet
  have hl : IsPreconnected L := (cardioid_connected cardioid_image).subset_closure
    (fun z hz => ⟨subset_closure hz,fun he => hf.2
      ((show z = c from he) ▸ mainCardioid_subset_interior_mandelbrotSet hz)⟩) sdiff_subset
  have hu : IsPreconnected U := by
    rcases U.eq_empty_or_nonempty with he|⟨z,_,R,g,hr,_⟩
    · rw [he];exact isPreconnected_empty
    have hu : U = mandelbrotSet ∩ Schleicher.side g := by
      ext w
      constructor
      · rintro ⟨hw,Q,h,hq,hw'⟩
        have hh := point_injective (hq.trans hr.symm)
        subst Q
        exact ⟨hw,hw'⟩
      exact fun hw => ⟨hw.1,R,g,hr,hw.2⟩
    rw [hu]
    exact (inside_connected (frame g).wake).2
  have hs : L ∪ U ⊆ mandelbrotSet \ {c} := by
    rintro z (h|⟨hz,R,g,he,ht⟩)
    · exact ⟨hm h.1,h.2⟩
    · exact ⟨hz,fun he' => tip_outside g ((show z = R.point from
        (show z = c from he').trans he.symm) ▸ ht)⟩
  apply AtMostTwo.enlarge (V := L ∪ U) ⟨L,U,hl,hu,rfl⟩ hs
  rintro x hx
  by_cases h : x ∈ closure mainCardioid
  · exact ⟨x,Or.inl ⟨h,hx.2⟩,mem_connectedComponentIn hx⟩
  obtain ⟨R,g,hr,he⟩ := exterior_primary_wake hx.1 h
  by_cases ht : R.point = c
  · exact ⟨x,Or.inr ⟨hx.1,R,g,ht,hr⟩,mem_connectedComponentIn hx⟩
  have hw := (frame g).wake
  refine ⟨R.point,Or.inl ⟨he,ht⟩,(closed_wake_continuum hw).2.2.subset_connectedComponentIn ?_ ?_ ?_⟩
  · rw [wake_formula hw]; exact mem_insert _ _
  · intro y hy
    refine ⟨hy.1,fun hy' => ?_⟩
    rw [show y = c from hy',wake_formula hw] at hy
    exact wake_misses_cardioid hw hc (hy.resolve_left (Ne.symm ht)).2
  · exact ⟨hx.1,subset_closure hr⟩

end LeanLibrary.TowerBarrier
