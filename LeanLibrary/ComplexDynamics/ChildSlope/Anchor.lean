module

public import LeanLibrary.ComplexDynamics.TransportWinding.Result

/-! Tilt of the critically normalized logarithm. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildSlope
open LeanLibrary.PassageLog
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

/-- The sum has constant exponential. Its value at the mark fixes every
integer of the logarithm on the entire band. -/
theorem anchored (q : Lift s (band B) U Y) (h1 : (1:ℂ) ∈ band B)
    (hg : ContinuousOn G (band B)) (hw : ContinuousOn W (band B))
    (he : ∀ w ∈ band B, U w * Complex.exp (G w) * Complex.exp (W w) = x)
    (hz : z ∈ band B) :
    ChildLift.factor s * Y z + G z + W z = G 1 + W 1 := by
  let F (z : ℂ) := ChildLift.factor s * Y z + G z + W z
  have hc : ContinuousOn F (band B) := ((continuousOn_const.mul q.cont).add hg).add hw
  have hf (w : ℂ) (h : w ∈ band B) : Complex.exp (F w) = x / criticalValue := by
    unfold F
    rw [Complex.exp_add, Complex.exp_add, ChildLift.scale q h, ← he _ h]
    ring
  have hh := Complex.isCoveringMap_exp.constOn_of_comp (convex_band B).isPreconnected hc
    (fun z hz y hy => Subtype.ext ((hf z hz).trans (hf y hy).symm)) hz h1
  unfold F at hh
  rwa [q.mark,mul_zero,zero_add] at hh

theorem signs (hs : Sign s) (x : ℂ) :
    |(ChildLift.factor s * x).im| = 2*Real.pi*|x.re| ∧
    |(ChildLift.factor s * x).re| = 2*Real.pi*|x.im| := by
  rcases hs with rfl|rfl <;>
    simp [ChildLift.factor,kappa,mul_re,mul_im,abs_mul,abs_of_pos Real.pi_pos]

def markCost := |Real.log ‖criticalValue‖|

theorem norm_read (q : Lift s (band B) U Y)
    (he : U z * Complex.exp x = y) (hz : z ∈ band B) :
    |Real.log ‖y‖| ≤ markCost + 2*Real.pi*|(Y z).im| + ‖x‖ := by
  have hc : criticalValue ≠ 0 := by norm_num [criticalValue]
  have hu : U z = Complex.exp (ChildLift.factor s * Y z) * criticalValue := by
    rw [ChildLift.scale q hz,div_mul_cancel₀ _ hc]
  rw [← he, hu,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (norm_ne_zero_iff.mpr hc),Real.log_exp,Real.log_exp]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (abs_re_le_norm x)
  rw [add_comm markCost,← (signs q.sign (Y z)).2]
  exact abs_add_le _ _

end LeanLibrary.ChildSlope
