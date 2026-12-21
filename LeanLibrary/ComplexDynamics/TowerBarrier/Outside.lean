module

public import LeanLibrary.ComplexDynamics.TowerBarrier.Central
public import LeanLibrary.ComplexDynamics.Schleicher.Result

/-! TowerBarrier — Outside. -/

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

theorem outside_connected (hw : WakeData ξ η k c) (h : AtMostTwo (mandelbrotSet \ {c})) :
    IsConnected (mandelbrotSet \ closedWake ξ η c) := by
  let W := openWake ξ η c
  have hn : (0:ℂ) ≠ c := by
    intro he
    exact (vertex_frontier hw).2 (he ▸ mainCardioid_subset_interior_mandelbrotSet zero_mem_mainCardioid)
  have hz : (0:ℂ) ∈ mandelbrotSet \ closedWake ξ η c := by
    rw [wake_formula hw]
    exact ⟨zero_mem_mandelbrotSet,fun he =>
      wake_misses_cardioid hw (subset_closure zero_mem_mainCardioid) (he.resolve_left hn).2⟩
  have he (z) : z ∈ mandelbrotSet \ closedWake ξ η c ↔ z ∈ mandelbrotSet \ {c} ∧ z ∉ W := by
    rw [wake_formula hw]
    simp only [W,Set.mem_sdiff,mem_insert_iff,mem_inter_iff,mem_singleton_iff]
    tauto
  have hs (A : Set ℂ) (ha : IsPreconnected A) (hi : A ⊆ mandelbrotSet \ {c}) :
      A ⊆ W ∨ A ⊆ mandelbrotSet \ closedWake ξ η c := by
    by_cases hm : (A ∩ W).Nonempty
    · exact Or.inl (connected_side (wake_open hw) (root_in_plane hw) ha
        (hi.trans sdiff_subset) (fun h => (hi h).2 rfl) hm)
    exact Or.inr fun z h => (he z).mpr ⟨hi h,fun hh => hm ⟨z,h,hh⟩⟩
  obtain ⟨A,B,hA,hB,hU⟩ := h
  have h₁ := hs A hA (subset_union_left.trans hU.subset)
  have h₂ := hs B hB (subset_union_right.trans hU.subset)
  have ht : mandelbrotSet \ closedWake ξ η c ⊆ A ∪ B :=
    fun z h => hU.symm.subset ((he z).mp h).1
  have ho : ¬ (A ⊆ W ∧ B ⊆ W) := fun h =>
    ((he _).mp hz).2 (union_subset h.1 h.2 (ht hz))
  have hi : ¬ (A ⊆ mandelbrotSet \ closedWake ξ η c ∧ B ⊆ mandelbrotSet \ closedWake ξ η c) := by
    rintro ⟨h₁,h₂⟩
    obtain ⟨x,hx,hx'⟩ := (inside_connected hw).nonempty
    have hm : x ∈ A ∪ B :=
      hU.symm.subset ⟨hx,fun hh => root_excluded hw ((show x = c from hh) ▸ hx')⟩
    exact ((he _).mp (union_subset h₁ h₂ hm)).2 hx'
  refine ⟨⟨_,hz⟩,?_⟩
  rcases h₁ with ha|ha <;> rcases h₂ with hb|hb
  · exact (ho ⟨ha,hb⟩).elim
  · have hh : mandelbrotSet \ closedWake ξ η c = B :=
      Subset.antisymm (fun z hz => (ht hz).resolve_left (fun h => ((he z).mp hz).2 (ha h))) hb
    rwa [hh]
  · have hh : mandelbrotSet \ closedWake ξ η c = A :=
      Subset.antisymm (fun z hz => (ht hz).resolve_right (fun h => ((he z).mp hz).2 (hb h))) ha
    rwa [hh]
  · exact (hi ⟨ha,hb⟩).elim

end LeanLibrary.TowerBarrier
