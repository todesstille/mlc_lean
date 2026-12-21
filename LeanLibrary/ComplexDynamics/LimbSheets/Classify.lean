module

public import LeanLibrary.ComplexDynamics.LimbSheets.Lift

/-! LimbSheets — Classify. -/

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

theorem unique_lift (hw : WakeData ξ η k (param x))
    (ht : AtMostTwo (mandelbrotSet \ {param x}))
    (e : Section H (closedWake ξ η (param x))) (hx : H (param x) = x) :
    BoundedLimb x (lifted ξ η x H) ∧ ∀ D, BoundedLimb x D → D = lifted ξ η x H := by
  obtain ⟨z,hz⟩ := (inside_connected hw).nonempty
  have hh : H z ∈ lifted ξ η x H := mem_image_of_mem H hz
  have hb : Bornology.IsBounded (lifted ξ η x H) :=
    (e.compact.image_of_continuousOn (fun c h => (e.continuous c h).continuousWithinAt)).isBounded.subset
      (image_mono (inner_closed hw))
  refine ⟨⟨hb,_,lift_subset hw e hh,(lift_component hw e hx hh).symm⟩,?_⟩
  rintro D ⟨hd,y,hy,rfl⟩
  rcases dichotomy hw ht e hx hy with hu|hu
  · exact (core_unbounded (turn_external hw (vertex_closed hw))
      (hd.subset (connectedComponentIn_eq hu).subset)).elim
  exact lift_component hw e hx hu

/-- In the first rotation plane removal of a single lift gives precisely
one unbounded component and one bounded component. The latter maps onto
the entire open side of the wake in M. -/
theorem classify (hw : WakeData ξ η k (param x))
    (ht : AtMostTwo (mandelbrotSet \ {param x})) :
    ¬ Bornology.IsBounded (core x) ∧ ∃ D, BoundedLimb x D ∧
      (∀ B, BoundedLimb x B → B = D) ∧ x ∈ closure D ∧
      param '' D = TowerBarrier.inner ξ η (param x) ∧ InjOn param (insert x D) ∧
      ∀ y ∈ punctured x, connectedComponentIn (punctured x) y = core x ∨
        connectedComponentIn (punctured x) y = D := by
  have hm := vertex_closed hw
  obtain ⟨H,e,hx⟩ := section_exists hm (turn_external hw) (closed_wake_continuum hw).1
  obtain ⟨hb,he⟩ := unique_lift hw ht e hx
  refine ⟨core_unbounded (turn_external hw hm),_,hb,he,lift_root hw e hx,?_,?_,?_⟩
  · refine Subset.antisymm (image_subset_iff.mpr (fun _ hz => lift_in hw e hz)) ?_
    exact fun z hz => ⟨_,mem_image_of_mem H hz,e.inverse _ (inner_closed hw hz)⟩
  · have hs : insert x (lifted ξ η x H) ⊆ H '' closedWake ξ η (param x) :=
      insert_subset ⟨_,hm,hx⟩ (image_mono (inner_closed hw))
    exact fun u hu v hv h =>
      (e.on_sheet (hs hu)).2.symm.trans ((congrArg H h).trans (e.on_sheet (hs hv)).2)
  intro y hy
  exact (dichotomy hw ht e hx hy).imp (fun h => (connectedComponentIn_eq h).symm)
    (lift_component hw e hx)

end LeanLibrary.LimbSheets
