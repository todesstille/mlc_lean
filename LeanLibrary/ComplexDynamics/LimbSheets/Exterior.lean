module

public import LeanLibrary.ComplexDynamics.LimbSheets.Attachment

/-! LimbSheets — Exterior. -/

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

/-- Collapse all parameters outside the primary wake to its root. If
the outer side reaches the primary wake, the collapse avoids the deletion. -/
theorem exterior_core (hw : WakeData ξ η k (param x))
    (ht : AtMostTwo (mandelbrotSet \ {param x}))
    (hp : WakeData α₁ β₁ n c) (hc : c ∈ closure mainCardioid)
    (e : Section P (closedWake α₁ β₁ c))
    (hy : param y ∈ openWake α₁ β₁ c) (he : P (param y) = y)
    (ho : param y ∈ outer ξ η (param x)) : y ∈ core x := by
  let V := outer ξ η (param x)
  let W := openWake α₁ β₁ c
  let A := collapseAway W c
  have hh : IsConnected V := outside_connected hw ht
  have hs : V ⊆ mandelbrotSet \ {param x} := by
    rintro z ⟨hz,hn⟩
    exact ⟨hz,fun he => hn ((show z = param x from he).symm ▸ vertex_closed hw)⟩
  have hx := turn_external hw (vertex_closed hw)
  have hz : (0:ℂ) ∉ W := wake_misses_cardioid hp (subset_closure zero_mem_mainCardioid)
  have hz' : (0:ℂ) ∈ V :=
    ⟨zero_mem_mandelbrotSet,fun h => (turn_external hw h).1.2 zero_mem_mainCardioid⟩
  have hn : c ≠ param x := by
    intro he'
    apply hz
    exact connected_side (wake_open hp) (root_in_plane hp) hh.2 (hs.trans sdiff_subset)
      (fun h => (hs h).2 he') ⟨_,ho,hy⟩ hz'
  have ha : A '' V ⊆ closedWake α₁ β₁ c := by
    rw [wake_formula hp,← collapse_image (root_in_plane hp)]
    exact image_mono (hs.trans sdiff_subset)
  have hb : x ∉ P '' (A '' V) := by
    rintro ⟨b,hb,hb'⟩
    have hu := (e.inverse _ (ha hb)).symm.trans (congrArg param hb')
    obtain ⟨z,hz,rfl⟩ := hb
    by_cases hw' : z ∈ W
    · exact (hs hz).2 (by simpa [A,collapseAway,hw'] using hu)
    exact hn (by simpa [A,collapseAway,hw'] using hu)
  have hf : c ∈ A '' V := ⟨0,hz',by simp [A,collapseAway,hz]⟩
  have hg := hh.2.image A ((collapse_continuous (root_in_plane hp)).mono (hs.trans sdiff_subset))
  exact join_cardioid hx e ha hg hb hf hc ⟨_,⟨param y,ho,by
    simp [A,collapseAway,show param y ∈ W from hy]⟩,he⟩

end LeanLibrary.LimbSheets
