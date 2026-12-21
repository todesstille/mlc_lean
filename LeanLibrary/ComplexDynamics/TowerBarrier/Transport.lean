module

public import LeanLibrary.ComplexDynamics.TowerBarrier.Cardioid
public import LeanLibrary.ComplexDynamics.Schleicher.Result

/-! TowerBarrier — Transport. -/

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

variable {R : Root}

theorem image_two (R : Root) (d : mandelbrotSet)
    (ht : AtMostTwo (mandelbrotSet \ {(d:ℂ)})) :
    AtMostTwo (R.locus \ {(R.onM d:ℂ)}) := by
  classical
  let f := fun z : ℂ => if hz : z ∈ mandelbrotSet then (R.onM ⟨z,hz⟩:ℂ) else 0
  have he (z : mandelbrotSet) : f z = (R.onM z:ℂ) := dite_eq_left z.2
  have hh : ContinuousOn f mandelbrotSet := by
    rw [continuousOn_iff_continuous_domRestrict,show mandelbrotSet.domRestrict f =
      fun z => (R.onM z:ℂ) from funext he]
    exact continuous_subtype_val.comp R.continuous_onM
  have hi : f '' (mandelbrotSet \ {(d:ℂ)}) = R.locus \ {(R.onM d:ℂ)} := by
    rw [← R.range_onM]
    ext x
    constructor
    · rintro ⟨z,⟨hz,hn⟩,rfl⟩
      rw [he ⟨z,hz⟩]
      exact ⟨⟨⟨z,hz⟩,rfl⟩,fun h => hn (congrArg Subtype.val
        (R.closedEmbedding_onM.injective (Subtype.ext h)))⟩
    rintro ⟨⟨z,rfl⟩,hn⟩
    exact ⟨_,⟨z.2,fun h => hn (congrArg (fun y => (R.onM y:ℂ)) (Subtype.ext h))⟩,he z⟩
  rw [← hi]
  exact ht.image (hh.mono sdiff_subset)

/-- The number of complementary sides cannot increase under tuning at
a point distinct from all the tips of the outer copy. -/
theorem off_tips (R : Root) (hc : c ∈ R.locus) (hn : c ∉ tunedTips R)
    (ht : AtMostTwo (R.locus \ {c})) : AtMostTwo (mandelbrotSet \ {c}) := by
  apply ht.enlarge (sdiff_subset_sdiff_left R.locus_subset)
  intro x hx
  by_cases hh : x ∈ R.locus
  · exact ⟨x,⟨hh,hx.2⟩,mem_connectedComponentIn hx⟩
  obtain ⟨K,hK,hs,_,hm,t,hT,he⟩ := exterior_bridge R hx.1 hh
  have hint := he.symm.subset (mem_singleton _)
  have hne : t ≠ c := fun ht => hn (ht ▸ hT)
  refine ⟨t,⟨hint.2,hne⟩,hs.2.subset_connectedComponentIn hint.1 ?_ hm⟩
  intro z hz
  refine ⟨hK hz,fun hh' => ?_⟩
  rw [show z = c from hh'] at hz
  exact hne (Eq.symm (show c = t from he.subset ⟨hz,hc⟩))

end LeanLibrary.TowerBarrier
