module

public import LeanLibrary.ComplexDynamics.MovingPhase.Disk

/-! MovingPhase — Selection. -/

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

structure Selection (F : ℂ → ℂ → ℂ) (A : ℂ → ℂ) (X : Set ℂ) (r : ℝ) (g : ℂ → ℂ) : Prop where
  local_map : ∀ w ∈ X, Small (F w) (A w) r
  distance : ∀ w ∈ X, dist (g w) (A w) ≤ r/2
  equation : ∀ w ∈ X, F w (g w) = g w
  unique : ∀ w ∈ X, ∀ z ∈ closedBall (A w) (2*r), F w z = z → z = g w

theorem select (h : ∀ w ∈ X, Small (F w) (A w) r) :
    ∃ g, Selection F A X r g := by
  choose! g hg hu using fun w hw => ExistsUnique.exists (h w hw).fixed
  refine ⟨g,h,?_,hu,?_⟩
  · intro w hw
    rw [← hu w hw]
    exact (h w hw).close _ (closedBall_subset_closedBall
      (by linarith [(h w hw).pos]) (hg w hw))
  intro w hw z hz he
  have hb : z ∈ closedBall (A w) r := by
    have hh := (h w hw).close _ hz
    rw [he] at hh
    exact mem_closedBall.mpr (hh.trans (half_le_self (h w hw).pos.le))
  exact (h w hw).fixed.unique ⟨hb,he⟩ ⟨hg w hw,hu w hw⟩

theorem Selection.mem (h : Selection F A X r g) (hw : w ∈ X) :
    g w ∈ closedBall (A w) r :=
  mem_closedBall.mpr ((h.distance _ hw).trans (half_le_self (h.local_map _ hw).pos.le))

theorem Selection.approx (h : Selection F A X r g) (hw : w ∈ X) (hx : x ∈ closedBall (A w) r)
    (n : ℕ) :
    (F w)^[n] x ∈ closedBall (A w) r ∧
      dist (g w) ((F w)^[n] x) ≤ (1/2:ℝ)^n * (2*r) := by
  have hs := h.local_map _ hw
  induction n with
  | zero =>
    rw [iterate_zero_apply,pow_zero,one_mul]
    exact ⟨hx,by linarith [dist_triangle_right (g w) x (A w),mem_closedBall.mp hx,
      mem_closedBall.mp (h.mem hw)]⟩
  | succ n ih =>
    rw [iterate_succ_apply',pow_succ',mul_assoc]
    refine ⟨hs.maps ih.1,?_⟩
    have hl := hs.lipschitz (h.mem hw) ih.1
    rw [h.equation _ hw] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))

theorem Selection.limit (h : Selection F A X r g) (hy : Y ⊆ X)
    (hf : ∀ w ∈ Y, f w ∈ closedBall (A w) r) :
    TendstoUniformlyOn (fun n w => (F w)^[n] (f w)) g atTop Y := by
  have hl : Tendsto (fun n : ℕ => (1/2:ℝ)^n * (2*r)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (2*r)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn
  exact fun w hw => (h.approx (hy hw) (hf w hw) n).2.trans_lt hn

end LeanLibrary.MovingPhase
