module

public import LeanLibrary.ComplexDynamics.LimbSheets.Result

/-! Upper estimates at every lift of a small limb. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundedTransfer

open LeanLibrary.TraceBarrier LeanLibrary.TowerBarrier LeanLibrary.Tuning LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake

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

theorem connected_limb (h : BoundedLimb x D) : IsPreconnected D := by
  obtain ⟨_,u,_,rfl⟩ := h
  exact isPreconnected_connectedComponentIn

theorem on_branch (hw : WakeData ξ η k (param x))
    (ht : AtMostTwo (mandelbrotSet \ {param x})) (h : BoundedLimb x D) :
    ∃ s, Sign s ∧ ∀ u ∈ D, param u ∈ outside ∧ turn u = branch s (param u) ∧
      sectionAt s x (param u) = u := by
  obtain ⟨s,hs,he⟩ := two_choices x
  have hv := turn_external hw
  have hx := hv (vertex_closed hw)
  have e : Section (sectionAt s x) (closedWake ξ η (param x)) :=
    ⟨hv,(closed_wake_continuum hw).1,fun c h => section_continuous hs x (hv h),
      fun c h => section_value hs hx he (hv h)⟩
  have hd := (unique_lift hw ht e (section_center _ _)).2 D h
  rw [hd]
  refine ⟨s,hs,?_⟩
  intro u hu
  obtain ⟨hp,hq⟩ := e.on_sheet (image_mono (inner_closed hw) hu)
  exact ⟨hv hp,(congrArg turn hq.symm).trans (section_turn hs hx he (hv hp)),hq⟩

theorem log_bound (hs : Sign s) (hc : c ∈ outside) :
    ‖Complex.log (s * branch s c)‖ ≤ 7 := by
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [log_re,log_im,norm_mul,show ‖s‖ = 1 by rcases hs with rfl|rfl <;> simp,one_mul,
    abs_of_nonneg (Real.log_nonneg (branch_size hc hs))]
  have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (branch_size hc hs))
  linarith [branch_upper hc hs,abs_arg_le_pi (s * branch s c),Real.pi_lt_four]

theorem uniform_diam (hw : WakeData ξ η k (param x))
    (ht : AtMostTwo (mandelbrotSet \ {param x})) (h : BoundedLimb x D) :
    diam D ≤ 5 := by
  obtain ⟨s,hs,he⟩ := on_branch hw ht h
  apply diam_le_of_forall_dist_le (by norm_num)
  intro u hu v hv
  obtain ⟨ha,_,he₁⟩ := he u hu
  obtain ⟨hb,_,he₂⟩ := he v hv
  rw [dist_eq_norm,← he₁,← he₂,sectionAt,sectionAt,add_sub_add_left_eq_sub,
    ← sub_div,sub_sub_sub_cancel_right,norm_div]
  have hk := kappa_size.1
  apply (div_le_iff₀ (by linarith : 0 < ‖kappa‖)).mpr
  apply (norm_sub_le _ _).trans
  linarith [log_bound hs ha,log_bound hs hb]

end LeanLibrary.BoundedTransfer
