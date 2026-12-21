module

public import LeanLibrary.ComplexDynamics.RotationTree.Result

/-! Inverse multiplier sheets over the quadratic plane off the main cardioid. -/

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

/-- The two logarithm charts will be taken about opposite real directions. -/
def outside := (mandelbrotSet \ mainCardioid) \ {(1/4:ℂ)}

def baseSet := param ⁻¹' mandelbrotSet

def branch (s c : ℂ) := 1 + s*Complex.sqrt (1-4*c)

theorem slit (hc : c ∈ outside) : 1-4*c ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  by_cases hi : c.im = 0
  · have he : (c.re:ℂ) = c := by apply Complex.ext <;> simp [hi]
    have hm := (ofReal_mem_mandelbrotSet_iff.mp
      (show (c.re:ℂ) ∈ mandelbrotSet from he.symm ▸ hc.1.1)).2
    have hn : c.re ≠ 1/4 := by
      intro h
      apply hc.2
      change c = 1/4
      rw [← he,h]
      norm_num
    left
    simp
    linarith [hm.lt_of_ne hn]
  right
  simp [hi]

theorem branch_value (hs : Sign s) (c : ℂ) : cardioidParam (branch s c) = c := by
  have he := sq_sqrt (1-4*c)
  rcases hs with rfl|rfl <;> unfold cardioidParam branch <;> linear_combination -he/4

theorem two_choices (x : ℂ) :
    ∃ s, Sign s ∧ branch s (param x) = turn x := by
  have hh : (turn x - 1)^2 = Complex.sqrt (1-4*param x)^2 := by
    rw [sq_sqrt]
    unfold param cardioidParam
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
  · exact ⟨1,Or.inl rfl,by unfold branch;linear_combination -h⟩
  exact ⟨-1,Or.inr rfl,by unfold branch;linear_combination -h⟩

theorem branch_size (hc : c ∈ outside) (hs : Sign s) : 1 ≤ ‖branch s c‖ := by
  by_contra! h
  apply hc.1.2
  rw [cardioid_image]
  exact ⟨_,mem_ball_zero_iff.mpr h,branch_value hs c⟩

theorem log_slit (hc : c ∈ outside) (hs : Sign s) :
    s * branch s c ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hs with rfl|rfl
  · left
    simp [branch]
    linarith [sqrt_re_nonneg (1-4*c)]
  have he : (-1:ℂ)*branch (-1) c = Complex.sqrt (1-4*c)-1 := by unfold branch;ring
  rw [he]
  by_cases hi : (Complex.sqrt (1-4*c)).im = 0
  · left
    have hu := branch_size hc (s := -1) (Or.inr rfl)
    rw [← one_mul ‖_‖,← norm_one (α := ℂ),← norm_neg (1:ℂ),← norm_mul,he] at hu
    have hr : ((Complex.sqrt (1-4*c)).re:ℂ) = Complex.sqrt (1-4*c) := by apply Complex.ext <;> simp [hi]
    have hh : Complex.sqrt (1-4*c) ≠ 0 := by
      intro h
      exact slitPlane_ne_zero (slit hc) (by rw [← sq_sqrt (1-4*c),h];norm_num)
    have ht : 0 < (Complex.sqrt (1-4*c)).re := lt_of_le_of_ne (sqrt_re_nonneg _)
      (by intro h;apply hh;rw [← hr,← h,ofReal_zero])
    have hd : 1 ≤ |(Complex.sqrt (1-4*c)).re-1| := by
      rw [← Real.norm_eq_abs,← norm_real,ofReal_sub,ofReal_one,hr]
      simpa using hu
    simp
    rcases le_abs.mp hd with h|h <;> linarith
  right
  simpa

end LeanLibrary.RotationSheets
