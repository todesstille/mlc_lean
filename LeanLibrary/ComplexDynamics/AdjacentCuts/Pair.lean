module

public import LeanLibrary.ComplexDynamics.AdjacentCuts.Base

/-! AdjacentCuts — Pair. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AdjacentCuts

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

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalPotential
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants LeanLibrary.HighContraction LeanLibrary.HighSeriesLimit
open LeanLibrary.ExteriorStability LeanLibrary.ScaledIteration LeanLibrary.HighInjectivity
open LeanLibrary.RayQuadrant LeanLibrary.HighRayLevels
variable {c : ℂ} {H₀ : ℕ → ℂ → ℂ} {σ : ℝ}

open LeanLibrary.LeftRay LeanLibrary.SignedTip

open LeanLibrary.RayWindow

open LeanLibrary.DyadicTrace
variable {Q : ℂ → ℂ}

open LeanLibrary.CriticalCoordinate LeanLibrary.RayLink

open LeanLibrary.OrbitDirection LeanLibrary.ParameterContinuity

open LeanLibrary.RealCoordinate

open LeanLibrary.SheetArgument LeanLibrary.ParameterInfinity LeanLibrary.ExternalContraction

open LeanLibrary.DyadicOrientation LeanLibrary.PrimaryArc LeanLibrary.PrimaryWake LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.PeriodicSpacing LeanLibrary.MinimumArc
open LeanLibrary.PrimaryComponent LeanLibrary.PrimaryFourRays LeanLibrary.UnitFractionOrbit LeanLibrary.GapParameters

open LeanLibrary.CompanionWake

open LeanLibrary.BottomCut LeanLibrary.TraceBarrier LeanLibrary.WakeBoundary

structure Pair (n : ℕ) (x y : ℂ) (V : Set ℂ) (R : ℝ) : Prop where
  left : Hit (n+3) (n+2) x
  right : Hit (n+3) n y
  compact : IsCompact V
  connected : IsPreconnected V
  first : x ∈ V
  last : y ∈ V
  bounded : ∀ z ∈ V, ‖z‖ ≤ R ∧ z.im < 0
  contact : V ∩ OuterBridge.plane (n+3) ⁻¹' mandelbrotSet = {x,y}

theorem Pair.away (h : Pair n x y V R) (hw : WakeData ε ρ p c)
    (hc : c ∈ closure mainCardioid)
    (hl : c ≠ cardioidParam (primaryMultiplier (n+4)))
    (hr : c ≠ cardioidParam (primaryMultiplier (n+2))) :
    Disjoint V (OuterBridge.plane (n+3) ⁻¹' closedWake ε ρ c) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hm : z ∈ V ∩ OuterBridge.plane (n+3) ⁻¹' mandelbrotSet := ⟨hz,hz'.1⟩
  rw [h.contact,mem_insert_iff,mem_singleton_iff] at hm
  rcases hm with rfl|rfl
  · exact h.left.away hw hc hl hz'.2
  exact h.right.away hw hc hr hz'.2

theorem pair :
    ∃ R > 0, ∀ᶠ n : ℕ in atTop, ∃ x y V, Pair n x y V R := by
  obtain ⟨B,hB,h⟩ := ends
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨M,hM⟩ := eventually_atTop.1 whole_base
  refine ⟨B+3+Real.pi,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M] with n hn hm
  obtain ⟨x,S,hx⟩ := hN (n+2) (by omega)
  obtain ⟨y,T,hy⟩ := hN n hn
  have ha := hx.shift (j := 1)
  have hb := hy.shift (j := 3)
  simp only [Nat.cast_one,Nat.cast_ofNat] at ha hb
  have hu := hM (n+3) (by omega)
  let V := (S.image (fun z => z+1) ∪ segment ℝ (base 1) (base 3)) ∪ T.image (fun z => z+3)
  refine ⟨x+1,y+3,V,ha.target,hb.target,
    (ha.compact.union (StripCuts.compact_join _ _)).union hb.compact,
    IsPreconnected.union (base 3) (Or.inr (right_mem_segment ..)) hb.bottom
      (ha.connected.union (base 1) ha.bottom (left_mem_segment ..) (convex_segment ..).isPreconnected)
      hb.connected,Or.inl (Or.inl ha.start),Or.inr hb.start,?_,?_⟩
  · rintro z ((hz|hz)|hz)
    · exact ⟨(ha.bounded z hz).1.trans (by linarith [Real.pi_pos]),(ha.bounded z hz).2⟩
    · exact ⟨(hu _ hz).1.trans (by linarith),(hu _ hz).2.1⟩
    exact ⟨(hb.bounded z hz).1.trans (by linarith [Real.pi_pos]),(hb.bounded z hz).2⟩
  unfold V
  rw [union_inter_distrib_right,union_inter_distrib_right,ha.contact,hb.contact]
  have hv : segment ℝ (base 1) (base 3) ∩ OuterBridge.plane (n+3) ⁻¹' mandelbrotSet = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ hz => (hu _ hz.1).2.2 hz.2)
  rw [hv,union_empty,singleton_union]

end LeanLibrary.AdjacentCuts
