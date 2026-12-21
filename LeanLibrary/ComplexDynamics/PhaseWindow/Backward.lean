module

public import LeanLibrary.ComplexDynamics.QuadraticShot.Result

/-! Uniform return to a compact part of the repelling sheet. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseWindow

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

/-- The escape estimate gives a logarithmic error in actual inverse time. -/
theorem inverse_orbit (hk : IsCompact K) (hi : K ⊆ X) :
    ∃ B > 0, ∀ {f S g}, Branch f S g → ∀ u ∈ K, ∀ n : ℕ,
    ‖RepellingFatou.time f (g^[n] u) - (n:ℂ)‖ ≤ B + 4000000*Real.log ((n:ℝ)+1) := by
  obtain ⟨C,hC,h⟩ := linear_escape hk hi
  obtain ⟨N,hN⟩ := exists_nat_gt (C+8000000)
  refine ⟨C+20*N,by linarith,?_⟩
  intro f S g hg u hu n
  let T (k : ℕ) := RepellingFatou.time f (g^[k] u)
  have aux (k : ℕ) (hl : k ≤ N) :
      ‖T k - (k:ℂ)‖ ≤ C+20*N + 4000000*Real.log ((k:ℝ)+1) := by
    have hh := RepellingFatou.time_norm hg.based.base (g^[k] u)
    have h₀ : (k:ℝ) ≤ N := by exact_mod_cast hl
    have hl' : 0 ≤ Real.log ((k:ℝ)+1) := Real.log_nonneg (by simp)
    apply le_trans (norm_sub_le _ _)
    rw [Complex.norm_natCast]
    unfold T
    linarith [(h hg u hu k).2,Nat.cast_nonneg (α := ℝ) N]
  induction n with
  | zero => exact aux _ (Nat.zero_le _)
  | succ n ih =>
    rcases lt_or_ge n N with hn|hn
    · exact aux _ hn
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 3*(n:ℝ)+2 ≤ ‖project (g^[n] u)‖ := by
      linarith [(h hg u hu n).1,(abs_le.mp (abs_re_le_norm (project (g^[n] u)))).1]
    have he := RepellingFatou.error hg (hg.maps.iterate n (hi hu)) (by linarith)
    have hu' : ‖T (n+1)-T n-1‖ ≤ 4000000/((n:ℝ)+1+1) := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)+1+1 ≤ ‖project (g^[n] u)‖)
        (norm_nonneg _)).trans (by simpa only [T,iterate_succ_apply'] using he)
    have hlog := Real.log_le_sub_one_of_pos
      (show 0 < ((n:ℝ)+1)/((n:ℝ)+1+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity),
      show ((n:ℝ)+1)/((n:ℝ)+1+1)-1 = -1/((n:ℝ)+1+1) by field_simp;ring] at hlog
    change ‖T (n+1) - (↑(n+1:ℕ):ℂ)‖ ≤ _
    rw [Nat.cast_succ,Nat.cast_succ,
      show T (n+1) - ((n:ℂ)+1) = (T (n+1)-T n-1)+(T n-n) by ring]
    apply le_trans (norm_add_le _ _)
    change ‖T n - (n:ℂ)‖ ≤ _ at ih
    rw [div_eq_mul_inv] at hlog hu'
    linarith

end LeanLibrary.PhaseWindow
