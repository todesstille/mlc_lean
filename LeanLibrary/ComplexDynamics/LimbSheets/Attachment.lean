module

public import LeanLibrary.ComplexDynamics.LimbSheets.Cardioid

/-! LimbSheets — Attachment. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LimbSheets

open LeanLibrary.TraceBarrier LeanLibrary.TowerBarrier LeanLibrary.Tuning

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


open LeanLibrary.MandelbrotConnected LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake
variable {α₁ β₁ : ℝ}

theorem vertex_closed (hw : WakeData ξ η k c) : c ∈ closedWake ξ η c := by
  rw [wake_formula hw];exact mem_insert _ _

theorem turn_external (hw : WakeData ξ η k c) : closedWake ξ η c ⊆ outside := by
  apply wake_outside hw
  let R : Root := ⟨c,k+1,(root_portrait hw).1⟩
  exact fun he => wake_noncusp (R := R) hw (Root.point_injective he)

theorem inner_closed (hw : WakeData ξ η k c) :
    TowerBarrier.inner ξ η c ⊆ closedWake ξ η c := by
  rw [wake_formula hw];exact subset_insert _ _

theorem inner_ne (hw : WakeData ξ η k c) (hy : y ∈ TowerBarrier.inner ξ η c) :
    y ≠ c := fun he => root_excluded hw (he ▸ hy.2)

theorem inner_limit (hw : WakeData ξ η k c) : c ∈ closure (TowerBarrier.inner ξ η c) := by
  obtain ⟨x,hx⟩ := (inside_connected hw).nonempty
  have hh : x ∈ mandelbrotSet \ {c} := ⟨hx.1,inner_ne hw hx⟩
  obtain ⟨z,hz,hz'⟩ := Schleicher.component_bump isCompact_mandelbrotSet
    mandelbrot_connected.isPreconnected hh isCompact_singleton (singleton_nonempty c)
    (singleton_subset_iff.mpr (vertex_closed hw).1)
  rwa [show z = c from hz',inner_eq hw hx] at hz

theorem join_cardioid (hx : param x ∈ outside) (e : Section P V) (hs : S ⊆ V)
    (hc : IsPreconnected S) (hn : x ∉ P '' S) (ha : c ∈ S)
    (he : c ∈ closure mainCardioid) : P '' S ⊆ core x := by
  have hp : P '' S ⊆ punctured x := by
    rintro _ ⟨z,hz,rfl⟩
    change param (P z) ∈ mandelbrotSet ∧ P z ≠ x
    rw [e.inverse _ (hs hz)]
    exact ⟨(e.domain (hs hz)).1.1,fun h => hn ⟨z,hz,h⟩⟩
  have hm := mem_image_of_mem P ha
  exact join_core (hc.image _ (fun z hz => (e.continuous _ (hs hz)).continuousWithinAt))
    hp hm (cardioid_core hx (by rwa [e.inverse _ (hs ha)]) (hp hm).2)

end LeanLibrary.LimbSheets
