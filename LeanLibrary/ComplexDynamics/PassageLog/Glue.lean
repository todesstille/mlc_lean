module

public import LeanLibrary.ComplexDynamics.PassageLog.Branches

/-! PassageLog — Glue. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PassageLog
open LeanLibrary.PassageCrossing
open LeanLibrary.ExteriorCylinder LeanLibrary.SignedFamily LeanLibrary.PetalSaturation
open LeanLibrary.ReflectedChild LeanLibrary.CriticalChartBox LeanLibrary.ReflectedLift
open LeanLibrary.SectorReflection LeanLibrary.SignedOrbit
open LeanLibrary.CalibratedPanel LeanLibrary.CommonPetal LeanLibrary.FamilyReturn
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

variable {d : Profile} {C δ μ : ℝ} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i : ℂ}

theorem nz {u : ℂ} (h : 0 < u.re) : u ≠ 0 := by
  intro e
  rw [e,zero_re] at h
  exact lt_irrefl _ h

theorem upper_exp (hx : x ∈ cutRegion) (hi : 0 ≤ x.im) :
    Complex.exp (upperLog x) = den x := by
  rw [upperLog,Complex.exp_add, Complex.exp_log (nz (upper_pos hx hi)),phase,
    sub_eq_add_neg,Complex.exp_add, Complex.exp_pi_mul_I,gap,den,neg_mul]
  rw [neg_mul kappa]
  have hh : Complex.exp (-(kappa*x)) * Complex.exp (kappa*x) = 1 := by
    rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  linear_combination hh

theorem lower_exp (hx : x ∈ cutRegion) (hi : x.im ≤ 0) :
    Complex.exp (lowerLog x) = den x :=
  Complex.exp_log (nz (lower_pos hx hi))

theorem glued (hx : x ∈ cutRegion) (hi : x.im = 0) : upperLog x = lowerLog x := by
  have hh := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp
    ((upper_exp hx hi.ge).trans (lower_exp hx hi.le).symm)
  obtain ⟨hl,hr⟩ := hx hi
  have hg := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl (upper_pos hx hi.ge)))
  have hd := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl (lower_pos hx hi.le)))
  have hu : |(upperLog x - lowerLog x).im| < 2*Real.pi := by
    rw [sub_im,upperLog,lowerLog,add_im,phase_im,Complex.log_im,Complex.log_im]
    rw [abs_lt]
    constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hh
  rw [hk] at hu
  simp [mul_im,mul_re,abs_mul,abs_of_pos Real.pi_pos] at hu
  rcases lt_trichotomy k 0 with hl'|he|hr'
  · have hh' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [neg_le_abs (k:ℝ),Real.pi_pos]
  · rw [he,Int.cast_zero,zero_mul] at hk
    exact sub_eq_zero.mp hk
  · have hh' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [le_abs_self (k:ℝ),Real.pi_pos]

theorem branch_exp (hx : x ∈ cutRegion) : Complex.exp (branch x) = den x := by
  unfold branch
  split_ifs with h
  · exact upper_exp hx h
  exact lower_exp hx (not_le.mp h).le

theorem branch_continuous : ContinuousOn branch cutRegion := by
  unfold branch
  apply ContinuousOn.if
  · intro x hx
    exact glued hx.1 ((frontier_le_subset_eq continuous_const continuous_im hx.2 : (0:ℝ) = x.im).symm)
  · intro x hx
    have hh : 0 ≤ x.im :=
      (isClosed_le continuous_const continuous_im).closure_subset hx.2
    exact ((show ContinuousAt phase x by unfold phase; fun_prop).add
      ((show ContinuousAt gap x by unfold gap; fun_prop).clog
        (mem_slitPlane_iff.mpr (.inl (upper_pos hx.1 hh))))).continuousWithinAt
  · intro x hx
    have hh : x.im ≤ 0 := closure_minimal
      (fun z hz => (not_le.mp hz).le) (isClosed_le continuous_im continuous_const) hx.2
    exact ((show ContinuousAt den x by unfold den; fun_prop).clog
        (mem_slitPlane_iff.mpr (.inl (lower_pos hx.1 hh)))).continuousWithinAt

end LeanLibrary.PassageLog
