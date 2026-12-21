module

public import LeanLibrary.ComplexDynamics.ReturnRecognition.Result
public import LeanLibrary.ComplexDynamics.RationalAttachments.Result

/-! Signed rational blocks with digits of absolute value at least two. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BlockFraction

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g b : ℂ → ℂ} {s z a v : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

/-- Denominators are signed, and consecutive substitutions use subtraction. -/
def ratio : List ℤ → ℚ
  | [] => 0
  | k :: w => ((k:ℚ) - ratio w)⁻¹

def Valid (w : List ℤ) := ∀ k ∈ w, 2 ≤ |(k:ℝ)|

theorem valid_cons : Valid (m::L) ↔ 2 ≤ |(m:ℝ)| ∧ Valid L := by
  simp [Valid]

theorem center (w : List ℤ) : fractions w 0 = (ratio w : ℂ) := by
  induction w with
  | nil => simp [fractions,ratio]
  | cons m w ih => simp [fractions,ratio,fraction,ih]

theorem gap (hm : 2 ≤ |(m:ℝ)|) (hz : z ∈ ball (0:ℂ) 1) : 1 < ‖(m:ℂ)-z‖ := by
  have he := norm_sub_norm_le (m:ℂ) z
  rw [norm_intCast] at he
  linarith [mem_ball_zero_iff.mp hz]

theorem maps (hw : Valid L) : MapsTo (fractions L) (ball 0 1) (ball 0 1) := by
  induction L with
  | nil => exact mapsTo_id _
  | cons m w ih =>
    obtain ⟨hm,h⟩ := valid_cons.mp hw
    intro z hz
    rw [fractions,comp_apply,fraction,mem_ball_zero_iff,norm_inv]
    exact inv_lt_one_of_one_lt₀ (gap hm (ih h hz))

theorem center_inside (hw : Valid L) : (ratio L : ℂ) ∈ ball (0:ℂ) 1 := by
  rw [← center]
  exact maps hw (mem_ball_self zero_lt_one)

theorem den_change (hn : (m:ℂ)-θ ≠ 0) :
    (((m:ℚ)-θ)⁻¹.den:ℝ) = ‖(m:ℂ)-θ‖ * θ.den ∧
    (((m:ℚ)-θ)⁻¹.den:ℂ)^2 = (((m:ℂ)-θ)*θ.den)^2 := by
  let x : ℚ := m-θ
  have hx : (x:ℂ) = (m:ℂ)-θ := by simp [x]
  have hn' : x ≠ 0 := by intro h;apply hn;rw [← hx,h,Rat.cast_zero]
  have hd : x.den = θ.den := Rat.intCast_sub_den _ _
  have he : ((m:ℂ)-θ)*θ.den = x.num := by
    rw [← hx,Rat.cast_def,← hd,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr x.den_ne_zero)]
  change (x⁻¹.den:ℝ) = _ ∧ (x⁻¹.den:ℂ)^2 = _
  rw [Rat.den_inv,ite_eq_right (Rat.num_ne_zero.mpr hn'),he]
  constructor
  · have hh := congrArg norm he
    rw [norm_mul,norm_natCast,norm_intCast] at hh
    rw [hh]
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [← Int.cast_natCast,← Int.cast_pow,Int.natAbs_sq,Int.cast_pow]

theorem growth (hw : Valid (m::L)) : (ratio L).den < (ratio (m::L)).den := by
  have hg := gap (valid_cons.mp hw).1 (center_inside (valid_cons.mp hw).2)
  have he := (den_change (norm_pos_iff.mp (zero_lt_one.trans hg))).1
  rw [ratio]
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [he]
  exact lt_mul_of_one_lt_left (by exact_mod_cast (ratio L).den_pos) hg

theorem order (hw : Valid (m::L)) : 1 < (ratio (m::L)).den :=
  (show 1 ≤ (ratio L).den from (ratio L).den_pos).trans_lt (growth hw)

end LeanLibrary.BlockFraction
