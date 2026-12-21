module

public import LeanLibrary.ComplexDynamics.ReturnAltitude.Reciprocal

/-! ReturnAltitude — Location. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnAltitude

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake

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


variable {E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i}

theorem real_inj (h : Node p V (targetR r) P) (hr : SmallAngles r)
    (hx : x ∈ upper (targetR r)) (hy : y ∈ upper (targetR r))
    (he : param (P x) = param (P y)) : x = y := by
  obtain ⟨a,H,_,e,hh⟩ := h.physical
  have ht := ClosedComponents.closed_inj h.period e (closed_upper hx.2) (closed_upper hy.2)
    ((hh hx).symm.trans (he.trans (hh hy)))
  have hb : ‖x-y‖ < r := by
    have hu := mem_ball_zero_iff.mp hx.1
    have hv := mem_ball_zero_iff.mp hy.1
    unfold targetR scaleR at hu hv
    linarith [norm_sub_le x y,hr.pos]
  have hw := (exp_distance hr hb).1
  rw [ht,sub_self,norm_zero] at hw
  have hn : 0 < ‖turn y‖ := norm_pos_iff.mpr (exp_ne_zero _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left hw hn)
    (norm_nonneg _)))

theorem fraction_closed (L : List ℤ) (hi : 0 ≤ z.im) :
    0 ≤ (fractions L z).im := by
  induction L with
  | nil => exact hi
  | cons m w ih =>
    rw [fractions,comp_apply,fraction,inv_im,sub_im,intCast_im,zero_sub,neg_neg]
    exact div_nonneg ih (normSq_nonneg _)

theorem location (h : FromMain ang (mH,roots))
    (E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i)
    (d : Charted (chainPeriod ang n) n (mH n) r P) (hr : SmallAngles r)
    (ht : (ang n:ℂ) ∈ ball 0 (targetR r)) (hx : x ∈ upper (targetR r))
    (hne : x ≠ (ang n:ℂ)) : param (P x) ∉ side E n := by
  rw [side,wake_formula (E n).data.wake]
  intro hc
  rcases hc with he|ha
  · exact hne (real_inj d.node hr hx ⟨ht,by simp⟩
      ((show param (P x) = roots n from he).trans (marked h d.node ht).symm))
  exact Set.disjoint_left.mp (parent_excluded h.2 h.1 E n) ha.2
    (chart_parent d.node hx.1 hx.2)

theorem range_one (hr : SmallAngles r) :
    ball (0:ℂ) (targetR r) ⊆ ball 0 1 := by
  apply ball_subset_ball
  unfold targetR scaleR
  linarith [hr.small]

end LeanLibrary.ReturnAltitude
