module

public import LeanLibrary.ComplexDynamics.BandContinuation.Clamp

/-! BandContinuation — Extend. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BandContinuation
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

theorem beyond_analytic (q : Lift s (band B) Y Z) (hc : AnalyticOnNhd ℂ Y (band B)) :
    AnalyticOnNhd ℂ (beyond s B Y Z) (band B) := by
  intro x hx
  have hn := avoids q hx
  let F (z : ℂ) := Complex.log (Y z/Y x) / ChildLift.factor s + Z x
  have hh : AnalyticAt ℂ (fun z => Y z / Y x) x := (hc x hx).div_const
  have ha : AnalyticAt ℂ F x :=
    (hh.clog (by simp [div_self hn])).div_const.add analyticAt_const
  have hB : 1 ≤ B := le_trans hx.1 hx.2
  have ht : Tendsto (clamp B) (𝓝 x) (𝓝[band B] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (clamp_band hB)⟩
    simpa only [clamp_id hx] using (clamp_cont B).continuousAt (x := x) |>.tendsto
  have hu : ContinuousAt (fun z => Z (clamp B z)) x := by
    rw [ContinuousAt,clamp_id hx]
    exact (q.cont x hx).tendsto.comp ht
  let D (z : ℂ) := ChildLift.factor s * (F z - Z (clamp B z))
  have hd : ContinuousAt D x := continuousAt_const.mul (ha.continuousAt.sub hu)
  have he : ‖D x‖ < 3 := by simp [D,F,clamp_id hx,div_self hn]
  apply ha.congr
  filter_upwards [hd.norm (gt_mem_nhds he),(hc x hx).continuousAt.eventually_ne hn] with z hz hne
  have hl := abs_lt.mp ((abs_im_le_norm _).trans_lt
    (lt_trans (show ‖D z‖ < 3 from hz) Real.pi_gt_three))
  have h₀ : Complex.exp (D z) = Y z/Y (clamp B z) := by
    have hr := avoids q (clamp_band hB z)
    unfold D F
    rw [add_sub_assoc,mul_add,mul_div_cancel₀ _ (ChildLift.nonzero q.sign),
      Complex.exp_add, Complex.exp_log (div_ne_zero hne hn),relative q hx (clamp_band hB z)]
    field_simp
  rw [beyond,← h₀,Complex.log_exp hl.1 hl.2.le]
  unfold D
  rw [mul_div_cancel_left₀ _
    (ChildLift.nonzero q.sign),sub_add_cancel]

theorem extend (q : Lift s (band B) Y Z) (hc : AnalyticOnNhd ℂ Y (band B)) (hB : 1 ≤ B) :
    ∃ W, Lift s (band B) Y W ∧ AnalyticOnNhd ℂ W (band B) ∧ EqOn W Z (band B) := by
  have ha := beyond_analytic q hc
  have he := exact_on q
  exact ⟨_,⟨q.sign,ha.continuousOn,fun z hz => by rw [he hz,q.projects z hz],
    (he (show (1:ℂ) ∈ band B from ⟨by rw [AttractingSector.target];simp,by simpa using hB⟩)).trans
      q.mark⟩,ha,he⟩

end LeanLibrary.BandContinuation
