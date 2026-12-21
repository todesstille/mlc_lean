module

public import LeanLibrary.ComplexDynamics.CuspMirror.Reflection

/-! CuspMirror — Phase. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspMirror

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
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

/-- In a bounded phase disk the conjugated parameter is still in a
bounded disk at the same time. The additive cost is absolute. -/
theorem reflect_phase (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ B →
    param (reflected (angle m t)) = conj (OuterBridge.plane m t) ∧
    ∃ t', angle m t' = reflected (angle m t) ∧ ‖t' - conj t‖ < ‖cost 0‖ + 1 := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp reflection
  filter_upwards [angle_small B hr,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop B)] with m hm hB
  intro t ht
  let a := angle m t
  obtain ⟨hp,hd,hc⟩ := h (hm t (mem_closedBall_zero_iff.mpr ht)).1
  have ha : a ≠ 0 := by
    apply inv_ne_zero
    apply norm_pos_iff.mp
    apply lt_of_lt_of_le _ (re_le_norm _)
    rw [sub_re,natCast_re];linarith [re_le_norm t]
  obtain ⟨_,he⟩ := flip_sum ha hd
  refine ⟨hp,conj (t+cost a),?_,?_⟩
  · have hh : (m:ℂ)-conj (t+cost a) = (reflected a)⁻¹ := by
      rw [reflected,inv_neg,← map_inv₀,← map_natCast (conj : ℂ →+* ℂ) m,
        ← map_sub,← map_neg]
      congr 1
      rw [← he,show a⁻¹ = (m:ℂ)-t from inv_inv _]
      ring
    rw [angle,hh,inv_inv]
  rw [map_add,add_sub_cancel_left,Complex.norm_conj]
  exact hc

theorem conjugate_orbit (c : ℂ) (n : ℕ) :
    (quadraticMap (conj c))^[n] 0 = conj ((quadraticMap c)^[n] 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,quadraticMap,quadraticMap,map_add,map_pow]

end LeanLibrary.CuspMirror
