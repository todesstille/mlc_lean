module

public import LeanLibrary.ComplexDynamics.TowerBarrier.Inside
public import LeanLibrary.ComplexDynamics.Schleicher.Result

/-! TowerBarrier — Two. -/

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

def AtMostTwo (S : Set ℂ) : Prop :=
  ∃ A B, IsPreconnected A ∧ IsPreconnected B ∧ A ∪ B = S

def saturate (D V : Set ℂ) := ⋃ y ∈ V, connectedComponentIn D y

theorem sat_subset : saturate D V ⊆ D := by
  simp only [saturate,iUnion_subset_iff]
  exact fun _ _ => connectedComponentIn_subset _ _

theorem sat_preconnected (h : IsPreconnected V) (hs : V ⊆ D) :
    IsPreconnected (saturate D V) := by
  rcases V.eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he];simp [saturate,isPreconnected_empty]
  have he : saturate D V = connectedComponentIn D x := by
    refine Subset.antisymm ?_ (subset_iUnion₂_of_subset x hx Subset.rfl)
    apply iUnion₂_subset
    intro y hy
    exact (connectedComponentIn_eq (h.subset_connectedComponentIn hx hs hy)).symm.subset
  rw [he]
  exact isPreconnected_connectedComponentIn

theorem AtMostTwo.enlarge (h : AtMostTwo V) (hs : V ⊆ D)
    (ht : ∀ x ∈ D, ∃ y ∈ V, x ∈ connectedComponentIn D y) : AtMostTwo D := by
  obtain ⟨A,B,hA,hB,rfl⟩ := h
  refine ⟨saturate D A,saturate D B,sat_preconnected hA (subset_union_left.trans hs),
    sat_preconnected hB (subset_union_right.trans hs),
    Subset.antisymm (union_subset sat_subset sat_subset) ?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := ht _ hx
  rcases hy with hy|hy
  · exact Or.inl (mem_iUnion₂.mpr ⟨y,hy,he⟩)
  · exact Or.inr (mem_iUnion₂.mpr ⟨y,hy,he⟩)

theorem AtMostTwo.image (h : AtMostTwo V) (hf : ContinuousOn P V) : AtMostTwo (P '' V) := by
  obtain ⟨A,B,hA,hB,rfl⟩ := h
  exact ⟨_,_,hA.image _ (hf.mono subset_union_left),hB.image _ (hf.mono subset_union_right),
    (image_union _ _ _).symm⟩

end LeanLibrary.TowerBarrier
