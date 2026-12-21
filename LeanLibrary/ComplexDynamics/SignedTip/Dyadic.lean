module

public import LeanLibrary.ComplexDynamics.SignedTip.Labels
public import LeanLibrary.ComplexDynamics.ZeroRayLanding.Result

/-! SignedTip — Dyadic. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedTip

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

open LeanLibrary.TrappedReturn LeanLibrary.OuterBridge LeanLibrary.CenterRadius
variable {K : Set ℂ}

open LeanLibrary.CompanionTip LeanLibrary.ArmExterior LeanLibrary.CanonicalRays
open LeanLibrary.CanonicalFixedMarks LeanLibrary.RayPersistence LeanLibrary.ZeroRayLanding
open LeanLibrary.DynamicalRays

open LeanLibrary.Tuning.CriticalRay LeanLibrary.ClosedRay LeanLibrary.ExternalEscape
open LeanLibrary.MovingRayTurn LeanLibrary.ParameterRays LeanLibrary.ChildRayPortrait

/-- A critical relation at the companion point gives a dyadic
parameter access with exact depth, measured from the critical value. -/
theorem dyadic_label (hc : Companion a n) (hi : 0 < (param a).im)
    (ht : 0 < (turn a).im) :
    ∃ u, ‖u‖ = 1 ∧ landsAt (param a) u (param a) ∧ ParameterLands u (param a) ∧
      squareIter (n+1) u = 1 ∧ ∀ j ≤ n, squareIter j u ≠ 1 := by
  let c := param a
  obtain ⟨hb,_⟩ := canonical hc.1 hi ht
  have he (k : ℕ) : (quadraticMap c)^[k+1] 0 = (quadraticMap c)^[k] c := by
    simp [iterate_succ_apply,quadraticMap]
  have hh : (quadraticMap c)^[n+1] c = betaPoint c := by
    rw [← he,hb]
    exact hc.2.2.2.1
  obtain ⟨b,hb',_,_,_,hr⟩ := zero_landing hc.1 hi (chosen_chart hc.1)
  have he' : b = betaPoint c := tendsto_nhds_unique hb' (beta_lands hc.1).1
  have hp : IsPeriodicPt (quadraticMap c) 1 ((quadraticMap c)^[n+1] c) := by
    rw [hh]
    exact (beta_lands hc.1).2
  have hv : 1 < ‖value 1 (c,(quadraticMap c)^[n+1] c)‖ := by
    rw [hh,← he']
    simpa [value] using hr
  obtain ⟨_,_,u,hu,_,hl⟩ := accessible hc.1 one_pos hp hv
  have hj (k) := ray_after (show RayEnd c (seriesAt c) u c from ⟨chosen_chart hc.1,hu,hl⟩) hc.1 k
  have hm : squareIter (n+1) u ∈ fixedAccess c (betaPoint c) := by
    rw [← hh]
    exact ⟨(hj _).unit,(hj _).landing⟩
  have hn : c ≠ 1/4 := fun h => by change 0 < c.im at hi;rw [h] at hi;norm_num at hi
  rw [MarkedPrimaryLimb.beta_only hc.1 hn,mem_singleton_iff] at hm
  refine ⟨u,hu,hl,critical_parameter hc.1 hu hl one_pos (i := n+1)
    (by rw [square_succ,hm,one_pow]),hm,?_⟩
  intro j hj' he''
  have hy := hj j
  rw [he''] at hy
  have hz : (quadraticMap c)^[j] c = betaPoint c :=
    tendsto_nhds_unique hy.landing (beta_lands hc.1).1
  rw [← he,hb] at hz
  exact hc.2.2.2.2 (j+1) (by omega) hz

end LeanLibrary.SignedTip
