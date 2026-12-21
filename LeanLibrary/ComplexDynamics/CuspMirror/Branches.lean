module

public import LeanLibrary.ComplexDynamics.CuspMirror.Phase

/-! CuspMirror — Branches. -/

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

theorem root_reflect (hu : u ∈ slitPlane) (hv : v ∈ slitPlane) (he : v = conj u) :
    Complex.sqrt v = conj (Complex.sqrt u) := by
  have hh : Complex.sqrt v ^ 2 = conj (Complex.sqrt u) ^ 2 := by
    rw [← map_pow,sq_sqrt,sq_sqrt,he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
  · exact h
  have ht := (Complex.sqrt_re_pos_iff _).mpr hv
  rw [h,neg_re,conj_re] at ht
  linarith [(Complex.sqrt_re_pos_iff _).mpr hu]

theorem step_reflect (hu : u ∈ X) (hv : v ∈ X) (he : v = conj u) :
    stepQ v = conj (stepQ u) := by
  have hh := root_reflect (factor_slit hu) (factor_slit hv)
    (by simp [RepellingWedge.factor,project,he,map_ofNat])
  apply root_reflect (preQ_slit hu) (preQ_slit hv)
  unfold preQ signedRoot
  rw [hh]
  simp [he,map_ofNat]

theorem iterate_reflect (hu : u ∈ X) (hv : v ∈ X) (he : v = conj u) (n : ℕ) :
    stepQ^[n] v = conj (stepQ^[n] u) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact step_reflect (stepQ_maps.iterate n hu) (stepQ_maps.iterate n hv) ih

def seed (n : ℕ) (u a : ℂ) :=
  LiftedFamily.affine a (chain n (unrotate (u,a),a)^2)

theorem seed_initial (hu : u ∈ X) (hv : v ∈ X) (he : v = conj u) (n : ℕ) :
    seed n v 0 = conj (seed n u 0) := by
  simp only [seed,LiftedFamily.affine,LiftedFamily.scale,turn_jet.2.1,initial_chain,
    unrotate,neg_zero,zero_div,one_mul,iterate_reflect hu hv he n]
  simp [map_ofNat]

theorem seed_cont (hu : u ∈ X) (n : ℕ) : ContinuousAt (seed n u) 0 := by
  have hh : AnalyticAt ℂ (fun a => chain n (unrotate (u,a),a)) 0 := by
    have hc : AnalyticAt ℂ (chain n) (unrotate (u,0),0) := by
      simpa [unrotate,turn_jet.2.1] using analytic_chain hu n
    exact hc.comp (f := fun a => (unrotate (u,a),a))
      (((unrotate_analytic _).comp (analyticAt_const.prod analyticAt_id)).prod analyticAt_id)
  have hc := hh.continuousAt
  unfold seed LiftedFamily.affine LiftedFamily.scale
  have ht := turn_jet.2.2.continuousAt
  fun_prop

theorem seed_iter (hu : u ∈ X) (n : ℕ) :
    ∀ᶠ a : ℂ in 𝓝 0,
    (quadraticMap (param a))^[n] (seed n u a) = turn a * (27/16*u^2+1/2) := by
  have hi : unrotate (u,0) ∈ X := by simpa [unrotate,turn_jet.2.1] using hu
  have hc : ContinuousAt (fun a => (unrotate (u,a),a)) 0 :=
    ((unrotate_analytic _).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)).prodMk_nhds
      continuousAt_id
  filter_upwards [hc.eventually (stays_near hi n)] with a ha
  have he := (affine_conjugacy a).iterate_right n (chain n (unrotate (u,a),a)^2)
  rw [seed,← he,ha.hits,LiftedFamily.affine,LiftedFamily.scale,unrotate,mul_pow]
  linear_combination 27/16*turn a*u^2 * squared_turn a

end LeanLibrary.CuspMirror
