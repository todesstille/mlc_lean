module

public import LeanLibrary.ComplexDynamics.MovingPhase.Window

/-! MovingPhase — Equation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MovingPhase

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.StripCuts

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


open scoped NNReal
variable {X Y : Set ℂ} {d : ℂ → ℂ}

/-- The measured equation is F(w,z)=0. Its reference form is
f(z)-f(A(w)), where w ranges over the external target set. -/
def correct (f : ℂ → ℂ) (A : ℂ → ℂ) (F : ℂ → ℂ → ℂ) (w z : ℂ) :=
  z - F w z / deriv f (A w)

theorem Window.nonzero (h : Window f V Y r δ) (ha : a ∈ Y) : deriv f a ≠ 0 :=
  norm_pos_iff.mp (h.lower.trans_le (h.slope _ ha))

theorem Window.fixed_iff (h : Window f V Y r δ) (ha : A w ∈ Y) :
    correct f A F w z = z ↔ F w z = 0 := by
  rw [correct,sub_eq_self,div_eq_zero_iff]
  exact or_iff_left (h.nonzero ha)

theorem Window.small (h : Window f V Y r δ) (ha : A w ∈ Y)
    (hf : AnalyticOnNhd ℂ (F w) (closedBall (A w) (2*r)))
    (he : ∀ z ∈ closedBall (A w) (2*r),
      ‖F w z - (f z - f (A w))‖ ≤ δ*r/4) :
    Small (correct f A F w) (A w) r := by
  refine ⟨h.pos,fun z hz => analyticAt_id.fun_sub (hf z hz).div_const,?_⟩
  intro z hz
  have hd := h.nonzero ha
  have hh : correct f A F w z - A w =
      -((F w z - (f z - f (A w))) + (f z - f (A w) - deriv f (A w) * (z-A w))) /
        deriv f (A w) := by
    unfold correct
    field_simp
    ring
  rw [dist_eq_norm,hh,norm_div,norm_neg,div_le_iff₀ (norm_pos_iff.mpr hd)]
  apply (norm_add_le _ _).trans
  nlinarith [h.slope _ ha,h.pos,he _ hz,h.remainder ha hz]

structure Solves (F : ℂ → ℂ → ℂ) (A : ℂ → ℂ) (X : Set ℂ) (r : ℝ) (g : ℂ → ℂ) : Prop where
  pos : 0 < r
  distance : ∀ w ∈ X, dist (g w) (A w) ≤ r/2
  equation : ∀ w ∈ X, F w (g w) = 0
  unique : ∀ w ∈ X, ∀ z ∈ closedBall (A w) (2*r), F w z = 0 → z = g w

theorem Window.solve (h : Window f V Y r δ) (ha : MapsTo A X Y)
    (hf : ∀ w ∈ X, AnalyticOnNhd ℂ (F w) (closedBall (A w) (2*r)))
    (he : ∀ w ∈ X, ∀ z ∈ closedBall (A w) (2*r),
      ‖F w z - (f z - f (A w))‖ ≤ δ*r/4) :
    ∃ g, Solves F A X r g ∧ Selection (correct f A F) A X r g := by
  obtain ⟨g,hg⟩ := select (fun w hw => h.small (ha hw) (hf w hw) (he w hw))
  exact ⟨g,⟨h.pos,hg.distance,fun w hw => (h.fixed_iff (ha hw)).mp (hg.equation w hw),
    fun w hw z hz he => hg.unique w hw z hz ((h.fixed_iff (ha hw)).mpr he)⟩,hg⟩

theorem Solves.agree {t : ℝ} {A' g' : ℂ → ℂ} {X' : Set ℂ}
    (h : Solves F A X r g) (h' : Solves F A' X' t g')
    (hw : w ∈ X) (hw' : w ∈ X') (he : dist (A' w) (A w) + t/2 ≤ 2*r) :
    g' w = g w := by
  apply h.unique w hw _ _ (h'.equation w hw')
  exact mem_closedBall.mpr (by linarith [dist_triangle (g' w) (A' w) (A w),h'.distance w hw'])

end LeanLibrary.MovingPhase
