module

public import LeanLibrary.ComplexDynamics.LimbSheets.Dichotomy

/-! LimbSheets — Lift. -/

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

def lifted (ξ η : ℝ) (x : ℂ) (H : ℂ → ℂ) := H '' TowerBarrier.inner ξ η (param x)

theorem lift_root (hw : WakeData ξ η k (param x)) (e : Section H (closedWake ξ η (param x)))
    (hx : H (param x) = x) : x ∈ closure (lifted ξ η x H) := by
  have h := mem_closure_image (e.continuous _ (vertex_closed hw)) (inner_limit hw)
  rwa [hx] at h

theorem lift_in (hw : WakeData ξ η k (param x)) (e : Section H (closedWake ξ η (param x)))
    (hy : y ∈ lifted ξ η x H) : param y ∈ TowerBarrier.inner ξ η (param x) := by
  obtain ⟨z,hz,rfl⟩ := hy
  rwa [e.inverse _ (inner_closed hw hz)]

theorem lift_subset (hw : WakeData ξ η k (param x))
    (e : Section H (closedWake ξ η (param x))) : lifted ξ η x H ⊆ punctured x := by
  intro z hz
  have hh := lift_in hw e hz
  exact ⟨hh.1,fun h => inner_ne hw hh (congrArg param (show z = x from h))⟩

theorem lift_component (hw : WakeData ξ η k (param x))
    (e : Section H (closedWake ξ η (param x))) (hx : H (param x) = x)
    (hy : y ∈ lifted ξ η x H) : connectedComponentIn (punctured x) y = lifted ξ η x H := by
  have hp : x ∈ H '' closedWake ξ η (param x) := ⟨_,vertex_closed hw,hx⟩
  have hh := (inside_connected hw).2.image H (fun z hz =>
    (e.continuous _ (inner_closed hw hz)).continuousWithinAt)
  have he : ∀ c ∈ closedWake ξ η (param x), c ≠ param x →
      ∀ᶠ u in 𝓝 c, u ∈ mandelbrotSet → u ∈ closedWake ξ η (param x) := by
    intro z hz hn
    rw [wake_formula hw] at hz
    filter_upwards [(wake_open hw).mem_nhds (hz.resolve_left hn).2] with u hu hm
    exact ⟨hm,subset_closure hu⟩
  have hs := connectedComponentIn_subset (punctured x) y
  have hC := e.confined hp isPreconnected_connectedComponentIn hs he
    (mem_connectedComponentIn (lift_subset hw e hy)) (image_mono (inner_closed hw) hy)
  refine Subset.antisymm ?_ (hh.subset_connectedComponentIn hy (lift_subset hw e))
  intro z hz
  obtain ⟨hv,he'⟩ := e.on_sheet (hC hz)
  have hn : param z ≠ param x := fun ht =>
    (hs hz).2 (he'.symm.trans ((congrArg H ht).trans hx))
  rw [wake_formula hw] at hv
  exact ⟨_,hv.resolve_left hn,he'⟩

end LeanLibrary.LimbSheets
