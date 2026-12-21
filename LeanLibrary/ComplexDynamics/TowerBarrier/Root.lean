module

public import LeanLibrary.ComplexDynamics.TowerBarrier.Parent
public import LeanLibrary.ComplexDynamics.Schleicher.Result

/-! TowerBarrier — Root. -/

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

theorem wake_noncusp (hw : WakeData ξ η k R.point) : R ≠ cusp := by
  rintro rfl
  have hh : (0:ℂ) ∈ closedWake ξ η cusp.point :=
    (return_locus_compact hw).2.1 (by
      rw [← cusp.locus_eq hw,cusp_locus];exact zero_mem_mandelbrotSet)
  rw [wake_formula hw] at hh
  have hn : (0:ℂ) ≠ cusp.point := by change (0:ℂ) ≠ 1/4; norm_num
  exact wake_misses_cardioid hw (subset_closure zero_mem_mainCardioid) (hh.resolve_left hn).2

theorem punctured_copy (R : Root) : IsConnected (R.locus \ {R.point}) := by
  have hh := copy_minus_tip R ⟨1/4,cusp_parameter⟩ (Or.inl rfl)
  rwa [R.onM_cusp] at hh

theorem punctured_side (hw : WakeData ξ η k R.point) :
    R.locus \ {R.point} ⊆ mandelbrotSet ∩ openWake ξ η R.point := by
  intro z hz
  have hh := (return_locus_compact hw).2.1 ((R.locus_eq hw).subset hz.1)
  rw [wake_formula hw] at hh
  exact hh.resolve_left hz.2

/-- A decoration attached at the root cannot reach the open wake. -/
theorem root_piece_outside (hw : WakeData ξ η k R.point)
    (hk : AttachedPiece R x R.point V) (hx : x ∈ openWake ξ η R.point) : False := by
  obtain ⟨a,U,H,A,hh,ha⟩ := reference_access hw
  obtain ⟨y,hy⟩ := (punctured_copy R).nonempty
  have hl : direction ξ ∈ ({direction ξ,direction η} : Set ℂ) := Or.inl rfl
  have hr : direction η ∈ ({direction ξ,direction η} : Set ℂ) := Or.inr rfl
  have hg := (root_portrait hw).2.choose_spec
  have ht : TipPair ξ η k A (1/4) (direction ξ) (direction η) :=
    ⟨fun e => hg.lower.ne (gap_injective hg.upper (left_mem_Icc.mpr hg.lower.le)
      (right_mem_Icc.mpr hg.lower.le) e),endpoint_cantor hw hl,endpoint_cantor hw hr,
      (ha.endpoint hw hl).trans (ha.endpoint hw hr).symm,by rw [ha.endpoint hw hl]; exact cusp_tip⟩
  have hn : x ≠ R.point := fun h => root_excluded hw (h ▸ hx)
  have he : y ∉ connectedComponentIn (wakeBoundary ξ η R.point)ᶜ x := by
    unfold wakeBoundary
    rw [← R.onM_cusp] at hk hn hy ⊢
    exact ht.separates (wake_noncusp hw) hw ha hh ⟨1/4,cusp_parameter⟩ hk hn y hy.1 hy.2
  exact he ((connectedComponentIn_eq hx).subset (punctured_side hw hy).2)

end LeanLibrary.TowerBarrier
