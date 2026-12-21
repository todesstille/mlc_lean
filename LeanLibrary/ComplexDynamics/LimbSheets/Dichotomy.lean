module

public import LeanLibrary.ComplexDynamics.LimbSheets.Exterior

/-! LimbSheets — Dichotomy. -/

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

/-- Over the inner side the section agreeing at the root also agrees at
every point on the child side. -/
theorem inside_sheet (hw : WakeData ξ η k (param x))
    (e : Section H (closedWake ξ η (param x))) (hx : H (param x) = x)
    (hp : WakeData α₁ β₁ n c) (hc : c ∈ closure mainCardioid)
    (f : Section P (closedWake α₁ β₁ c)) (hx' : x ∈ P '' closedWake α₁ β₁ c)
    (hy : param y ∈ openWake α₁ β₁ c) (he : P (param y) = y)
    (ho : param y ∈ TowerBarrier.inner ξ η (param x)) :
    y ∈ H '' TowerBarrier.inner ξ η (param x) := by
  let V := TowerBarrier.inner ξ η (param x)
  have hh := inside_connected hw
  have ha : V ⊆ openWake α₁ β₁ c :=
    connected_side (wake_open hp) (root_in_plane hp) hh.2 inter_subset_left
      (fun h => wake_misses_cardioid hw hc h.2) ⟨_,ho,hy⟩
  have hV : V ⊆ closedWake α₁ β₁ c := fun _ hz => ⟨hz.1,subset_closure (ha hz)⟩
  have hi := inner_closed hw
  have hm : MapsTo param (H '' V) (closedWake α₁ β₁ c) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [e.inverse _ (hi hz)]
    exact hV hz
  have he' : x ∈ closure (H '' V) := hx ▸ mem_closure_image
    (e.continuous _ (vertex_closed hw)) (inner_limit hw)
  have hu := f.includes (hh.2.image H (fun z hz =>
    (e.continuous _ (hi hz)).continuousWithinAt)) hm he' hx'
  refine ⟨_,ho,?_⟩
  have he'' := (f.on_sheet (hu (mem_image_of_mem H ho))).2
  rwa [e.inverse _ (hi ho),he,eq_comm] at he''

theorem dichotomy (hw : WakeData ξ η k (param x))
    (ht : AtMostTwo (mandelbrotSet \ {param x}))
    (e : Section H (closedWake ξ η (param x))) (hx : H (param x) = x)
    (hy : y ∈ punctured x) :
    y ∈ core x ∨ y ∈ H '' TowerBarrier.inner ξ η (param x) := by
  have he := turn_external hw (vertex_closed hw)
  by_cases hh : param y ∈ closure mainCardioid
  · exact Or.inl (cardioid_core he hh hy.2)
  have hM : param y ∈ mandelbrotSet := hy.1
  obtain ⟨R,g,hr,hc⟩ := Schleicher.exterior_primary_wake hM hh
  have hp := (Root.frame g).wake
  have hV : param y ∈ closedWake (Root.frame g).a (Root.frame g).b R.point :=
    ⟨hM,subset_closure hr⟩
  obtain ⟨P,f,hy'⟩ := section_exists hV (turn_external hp) (closed_wake_continuum hp).1
  by_cases hu : x ∈ P '' closedWake (Root.frame g).a (Root.frame g).b R.point
  · have hn : param y ≠ param x := fun h =>
      hy.2 (hy'.symm.trans ((congrArg P h).trans (f.on_sheet hu).2))
    by_cases hm : param y ∈ closedWake ξ η (param x)
    · rw [wake_formula hw] at hm
      exact Or.inr (inside_sheet hw e hx hp hc f hu hr hy' (hm.resolve_left hn))
    exact Or.inl (exterior_core hw ht hp hc f hr hy' ⟨hM,hm⟩)
  exact Or.inl (join_cardioid he f Subset.rfl (closed_wake_continuum hp).2.2 hu
    (vertex_closed hp) hc ⟨_,hV,hy'⟩)

end LeanLibrary.LimbSheets
