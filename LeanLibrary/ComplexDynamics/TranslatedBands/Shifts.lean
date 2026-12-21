module

public import LeanLibrary.ComplexDynamics.ReturnAltitude.Result

/-! Simultaneous exclusion at the neighbouring integer phases. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TranslatedBands

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake LeanLibrary.ReturnAltitude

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


variable {W : List ℤ} {j : ℤ}
variable {E : ∀ i, LevelSector (chainPeriod ang) mH ang roots i}

theorem shift_phase (L : List ℤ) (m j : ℤ) (z : ℂ) :
    window L m z = fractions (L ++ [m-j]) (z-j) := by
  rw [BlockWindow.window,BlockWindow.join,comp_apply,comp_apply]
  simp only [fractions,comp_apply,id_eq,fraction,Int.cast_sub]
  rw [sub_sub_sub_cancel_right]

theorem integer_center (L : List ℤ) (m j : ℤ) :
    window L m j = offset (L ++ [m-j]) := by
  rw [shift_phase L m j,sub_self,BlockFraction.center,offset]

theorem regular_window (h : Valid L) (hx : 1 < ‖(m:ℂ)-x‖) (hy : 1 < ‖(m:ℂ)-y‖)
    (he : window L m x = window L m y) : x = y := by
  obtain ⟨b,hb⟩ := frame h m
  have hh := hb.subtract hx hy
  rw [he,sub_self,zero_mul] at hh
  exact sub_eq_zero.mp hh.symm

theorem distinct_integer (hl : Valid L) (hw : Valid W)
    (hm : 2 ≤ |(m:ℝ)|) (hj : 2 ≤ |((m-j:ℤ):ℝ)|)
    (hne : (j:ℂ) ≠ offset W) :
    offset (L ++ [m-j]) ≠ offset (L ++ m::W) := by
  rw [← integer_center,← at_tail]
  have hx : 1 < ‖(m:ℂ)-j‖ := by rw [← Int.cast_sub,norm_intCast];linarith
  exact fun h => hne (regular_window hl hx (gap hm (center_inside hw)) h)

theorem integer_ne (hw : Valid W) (hj : j ≠ 0) : (j:ℂ) ≠ offset W := by
  intro he
  have hh : ‖offset W‖ < 1 := mem_ball_zero_iff.mp (center_inside hw)
  rw [← he,norm_intCast] at hh
  exact hh.not_ge (by exact_mod_cast Int.one_le_abs hj)

end LeanLibrary.TranslatedBands
