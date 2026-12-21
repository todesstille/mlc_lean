module

public import LeanLibrary.ComplexDynamics.CenterHistory.Result

/-! An inscribed disk about the actual center in the lifted plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CenterRadius

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

open LeanLibrary.CenterContact
variable {d D₀ Y : ℝ}

open LeanLibrary.HeightBarrier LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge
open LeanLibrary.SheetEscape LeanLibrary.TransitArcs LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets

open LeanLibrary.CenterHistory
variable {P : ℂ → ℂ} {V : Set ℂ}

/-- Lower inradius from two separated multiplier values on the cap.
Apply growth estimates with any missed point as reference. -/
theorem inradius (hr : 0 < r) :
    ∃ c > (0:ℝ), ∀ {g : ℂ → ℂ} {p n : ℕ} {P : ℂ → ℂ} {D : Set ℂ},
      Inside p D (P 0) g → Bounds P r p n →
      (∀ z ∈ half r, g (turn z) = P z) →
      ∀ a : ℂ, 2^n * (‖a-g 0‖*(p:ℝ)^2) < c → a ∈ g '' disk := by
  let z : ℂ := ((r/2:ℝ):ℂ)*I
  let w : ℂ := ((r/2/2:ℝ):ℂ)*I
  have hz : z ∈ half r := point hr
  have hw : w ∈ half r :=
    ⟨ball_subset_ball (half_le_self hr.le) (point (half_pos hr)).1,(point (half_pos hr)).2⟩
  have hd : ‖z-w‖ = r/4 := by
    unfold z w
    rw [← sub_mul,norm_mul,norm_I,mul_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    ring
  let R := loss (turn z)+loss (turn w)
  have hR : 0 < R := add_pos (loss_pos _) (loss_pos _)
  refine ⟨r/4/R,by positivity,?_⟩
  intro g p n P D hg hb he a ha
  by_contra hn
  have hh (u) (hu : u ∈ disk) : g u ≠ a := fun h => hn ⟨_,hu,h⟩
  have h₀ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (hg.analytic _ (show (0:ℂ) ∈ disk from mem_ball_self zero_lt_one))).mp
      ⟨_,ball_mem_nhds _ zero_lt_one,hg.injective⟩
  have hu (v) (hv : v ∈ half r) : ‖P v-a‖ ≤ loss (turn v) * ‖a-g 0‖ := by
    rw [← he _ hv,norm_sub_rev a]
    exact relative hg.analytic hg.injective h₀ hh (turn_inside hv.2)
  have hm : ‖P z-P w‖ ≤ R*‖a-g 0‖ := by
    have hl := norm_sub_le_norm_sub_add_norm_sub (P z) a (P w)
    rw [norm_sub_rev a (P w)] at hl
    exact hl.trans (by unfold R;rw [add_mul];exact add_le_add (hu z hz) (hu w hw))
  have hl := (hb _ hz.1 _ hw.1).2
  rw [hd] at hl
  rw [lt_div_iff₀ hR] at ha
  apply not_lt.mpr hl
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (show (0:ℝ) ≤ 2^n by positivity))
  exact lt_of_eq_of_lt (by ring) ha

end LeanLibrary.CenterRadius
