module

public import LeanLibrary.ComplexDynamics.TransitArcs.Center

/-! TransitArcs — Landing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitArcs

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
open LeanLibrary.PhaseTargets
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

def Landing (a : ℂ) (N : ℕ) :=
  param a ∈ mandelbrotSet ∧ IsFixedPt (quadraticMap (param a)) (turn a/2) ∧
  (quadraticMap (param a))^[N+1] 0 = -(turn a/2) ∧
  (quadraticMap (param a))^[N+2] 0 = turn a/2 ∧
  ∀ k ≤ N+1, (quadraticMap (param a))^[k] 0 ≠ turn a/2

theorem affine_hit (he : turn a * orbit Qzero a N = z) :
    (quadraticMap (param a))^[N+1] 0 = turn a * (27/16*z + 1/2) := by
  rw [critical_link,LiftedFamily.affine,LiftedFamily.scale,← he]
  ring

theorem landing (he : turn a * orbit Qzero a N = -16/27) : Landing a N := by
  let c := param a
  let y := turn a/2
  have hf : IsFixedPt (quadraticMap c) y := by
    change quadraticMap c y = y
    unfold c y quadraticMap param cardioidParam;ring
  have hh : (quadraticMap c)^[N+1] 0 = -y := by
    rw [show (quadraticMap c)^[N+1] 0 = _ from affine_hit he]
    unfold y;ring
  have hh' : (quadraticMap c)^[N+2] 0 = y := by
    rw [iterate_succ_apply',hh,quadraticMap,neg_sq]
    exact hf
  have ha : c ∈ mandelbrotSet := by
    apply mem_mandelbrotSet_iff.mpr
    apply (filled_iter_iff c 0 (N+2)).mp
    rw [hh']
    exact Tuning.cycle_filled (n := 1) (by decide) hf
  refine ⟨ha,hf,hh,hh',?_⟩
  intro k hk hk'
  have hg : (quadraticMap c)^[N+1] 0 = y := by
    rw [← Nat.sub_add_cancel hk,iterate_add_apply,show (quadraticMap c)^[k] 0 = y from hk']
    exact hf.iterate _
  have hn : y ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) (by norm_num)
  exact hn (by linear_combination (hg.symm.trans hh) / 2)

theorem outside (hu : 1/2 ≤ ‖turn a‖) (he : turn a * orbit Qzero a N = -4) :
    param a ∉ mandelbrotSet := by
  intro hm
  have hh := radius_two hm ((filled_iter_iff _ _ (N+1)).mpr (mem_mandelbrotSet_iff.mp hm))
  rw [affine_hit he,norm_mul,show (27:ℂ)/16*(-4)+1/2 = -(25/4) by norm_num,
    norm_neg,norm_div,norm_ofNat,norm_ofNat] at hh
  linarith

end LeanLibrary.TransitArcs
