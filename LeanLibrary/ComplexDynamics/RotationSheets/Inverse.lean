module

public import LeanLibrary.ComplexDynamics.RotationSheets.Sheet

/-! Logarithmic sections through any preassigned lift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RotationSheets

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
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

def sectionAt (s x c : ℂ) :=
  x + (Complex.log (s*branch s c)-Complex.log (s*branch s (param x)))/kappa

theorem section_center (s x : ℂ) : sectionAt s x (param x) = x := by simp [sectionAt]

theorem section_value (hs : Sign s) (hx : param x ∈ outside)
    (he : branch s (param x) = turn x) (hc : c ∈ outside) :
    param (sectionAt s x c) = c := by
  have hn := slitPlane_ne_zero (log_slit hc hs)
  have ho := slitPlane_ne_zero (log_slit hx hs)
  have hk := kappa_size.2.2
  have ht : turn (sectionAt s x c) = branch s c := by
    rw [turn,sectionAt,mul_add,mul_div_cancel₀ _ hk,exp_add,exp_sub,exp_log hn,exp_log ho,
      ← turn,he]
    rw [he] at ho
    rw [mul_div_assoc',div_eq_iff ho]
    ring
  rw [param,ht,branch_value hs]

theorem section_continuous (hs : Sign s) (x : ℂ) (hc : c ∈ outside) :
    ContinuousAt (sectionAt s x) c := by
  have hh : ContinuousAt (fun z => Complex.sqrt (1-4*z)) c := by
    have hu := (mem_slitPlane_iff.mp (slit hc)).imp_left le_of_lt
    exact (continuousAt_sqrt hu).comp (f := fun z => 1-4*z) (by fun_prop)
  have hb : ContinuousAt (branch s) c :=
    continuousAt_const.add (continuousAt_const.mul hh)
  have hl := (differentiableAt_log (log_slit hc hs)).continuousAt.comp
    (f := fun z => s*branch s z) (continuousAt_const.mul hb)
  exact continuousAt_const.add ((hl.sub continuousAt_const).div_const kappa)

theorem param_deriv (x : ℂ) :
    HasDerivAt param ((turn x*kappa)*(1-turn x)/2) x := by
  have h := turn_deriv x
  convert (h.div_const 2).sub ((h.pow 2).div_const 4) using 1
  · funext y; simp [param,cardioidParam]
  norm_num
  ring

theorem param_ne (hx : param x ≠ 1/4) : deriv param x ≠ 0 := by
  have ht : 1 - turn x ≠ 0 := by
    intro he
    apply hx
    rw [param,cardioidParam,← sub_eq_zero.mp he]
    norm_num
  rw [(param_deriv x).deriv]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (exp_ne_zero _) kappa_size.2.2) ht) (by norm_num)

theorem local_sheet (hx : param x ∈ outside) :
    ∃ V ∈ 𝓝 x, InjOn param V :=
  (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (param_analytic x)).mpr (param_ne hx.2)

end LeanLibrary.RotationSheets
