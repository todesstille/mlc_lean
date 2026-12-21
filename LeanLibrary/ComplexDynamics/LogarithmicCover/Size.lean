module

public import LeanLibrary.ComplexDynamics.BandContinuation.Result

/-! Uniform coverage of the entire band by the critical region and the two ends. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LogarithmicCover
open LeanLibrary.BandContinuation
open LeanLibrary.CriticalUnion
open LeanLibrary.ConicalChart
open LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel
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

variable {j' k' : ℤ} {p q r' : ℕ}

def floorSize (A H : ℝ) :=
  ‖criticalValue‖ * Real.exp (-(2*Real.pi*(2*(H+32*(A+7)))))

theorem positive (A H : ℝ) : 0 < floorSize A H :=
  mul_pos (norm_pos_iff.mpr (by norm_num [criticalValue])) (Real.exp_pos _)

theorem low_bound {A : ℝ} (q : Lift s (band P) Y Z) (hz : z ∈ band P)
    (ht : |(Z z).re| ≤ A + 4*(1/256)*|(Z z).im|) (hh : Z z ∉ high H) :
    floorSize A H ≤ ‖Y z‖ := by
  have he : |(Z z).im| ≤ 2*(H+32*(A+7)) := by
    change ¬ H+32*(|(Z z).re|+7) < |(Z z).im| at hh
    linarith
  have hv := (ChildSlope.signs q.sign (Z z)).2
  have hu : -(2*Real.pi*(2*(H+32*(A+7)))) ≤ (ChildLift.factor s * Z z).re := by
    linarith [neg_le_abs (ChildLift.factor s * Z z).re,
      mul_le_mul_of_nonneg_left he (show 0 ≤ 2*Real.pi by positivity)]
  rw [← q.projects z hz]
  change floorSize A H ≤ ‖criticalValue*Complex.exp (ChildLift.factor s * Z z)‖
  rw [norm_mul,Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (norm_nonneg _)

def Decay (Y : ℂ → ℂ) (P ε : ℝ) :=
  ∀ z ∈ band P, (‖Y z‖-ε)*(1+‖z‖) ≤ 8/3

theorem decay {Z : ℂ → ℂ} (hl : Reference h Z) (he : ∀ w ∈ band P, ‖Y w-Z w‖ < ε) :
    Decay Y P ε := by
  intro z hz
  have ht : ‖Y z‖-ε ≤ ‖Z z‖ := by linarith [norm_sub_norm_le (Y z) (Z z),he z hz]
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 1+‖z‖)).trans (hl.ends z hz.1).2

theorem Decay.mirror {Y : ℂ → ℂ} (d : Decay Y P ε) : Decay (SectorReflection.mirror Y) P ε := by
  intro z hz
  simpa [SectorReflection.mirror] using d _ (conj_band hz)

end LeanLibrary.LogarithmicCover
