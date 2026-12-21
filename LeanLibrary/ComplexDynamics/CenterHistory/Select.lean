module

public import LeanLibrary.ComplexDynamics.CenterHistory.Sheet

/-! CenterHistory — Select. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CenterHistory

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

def initial (N n : ℕ) (u : ℂ) :=
  (quadraticMap (param (angle N u)))^[N-n+1] 0

theorem initial_limit (hl : (L : Filter ℕ) ≤ atTop) (hu : Tendsto U (L : Filter ℕ) (𝓝 z))
    (n : ℕ) :
    Tendsto (fun N => initial N n (U N)) (L : Filter ℕ)
      (𝓝 (MirrorLine.target (clock L n z))) := by
  have hh := moving_orbit (TransitBounds.late (n := n) hl) (hu.sub_const (n:ℂ)) 0
  have he : clock (L.map (fun k => k-n)) 0 (z-n) = clock L n z := by
    simp only [clock,Nat.cast_zero,sub_zero,Nat.sub_zero,profile,limUnder,Ultrafilter.coe_map,
      Filter.map_map,Function.comp_def]
  rw [he,iterate_zero_apply] at hh
  apply hh.congr'
  filter_upwards [(eventually_ge_atTop n).filter_mono hl] with N hN
  rw [zero_add,initial,change_time (n := n) (m := N-n) (show N = n+(N-n) by omega)]

theorem distinct_pulls {c V W : ℕ → ℂ}
    (hc : Tendsto c (L : Filter ℕ) (𝓝 (param 0)))
    (hv : Tendsto V (L : Filter ℕ) (𝓝 z)) (hw : Tendsto W (L : Filter ℕ) (𝓝 z))
    (hh : (quadraticMap (param 0))^[n] z = 0) :
    ∀ᶠ i in (L : Filter ℕ), (quadraticMap (c i))^[n] (V i) =
      (quadraticMap (c i))^[n] (W i) → V i = W i := by
  induction n generalizing V W z with
  | zero => exact Eventually.of_forall fun _ h => h
  | succ n ih =>
    have hn : z ≠ 0 := by intro h;rw [h] at hh;exact no_zero_return n hh
    have hu : z+z ≠ 0 := by rw [← two_mul];exact mul_ne_zero (by norm_num) hn
    rw [iterate_succ_apply] at hh
    have hm := ih (V := fun i => quadraticMap (c i) (V i))
      (W := fun i => quadraticMap (c i) (W i)) ((hv.pow 2).add hc) ((hw.pow 2).add hc) hh
    filter_upwards [hm,(hv.add hw).eventually (eventually_ne_nhds hu)] with i hi hu' h
    rw [iterate_succ_apply,iterate_succ_apply] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel (hi h)) with he|he
    · exact he
    · exact False.elim (hu' (by rw [he,neg_add_cancel]))

theorem seed_zero (n : ℕ) :
    (quadraticMap (param 0))^[n] (seed n (axis centerMark) 0) = 0 := by
  have hh := (seed_iter (axis_mem TransitArcs.marked.1) n).self_of_nhds
  rw [hh,marks_sq.1];ring

theorem match_limit (hl : (L : Filter ℕ) ≤ atTop)
    (hu : Tendsto U (L : Filter ℕ) (𝓝 z)) (hz : ‖z+1‖ ≤ 1/Real.pi)
    (he : ∀ᶠ N in (L : Filter ℕ), picture N (U N) = -8/27) (n : ℕ) :
    ∀ᶠ N in (L : Filter ℕ), initial N n (U N) = seed n (axis centerMark) (angle N (U N)) := by
  have hx : clock L 0 z = -8/27 := by
    apply tendsto_nhds_unique ((clock_convergence hl).tendsto_comp
      (clock_entire hl 0).continuous.continuousAt hu)
    exact tendsto_const_nhds.congr' (he.mono fun _ hh => hh.symm)
  have hy : MirrorLine.target (clock L n z) = seed n (axis centerMark) 0 := by
    simp only [history hl hx (margin hz),seed,LiftedFamily.affine,LiftedFamily.scale,
      unrotate,neg_zero,zero_div,turn_jet.2.1,one_mul,initial_chain,MirrorLine.target]
    ring
  have ht := initial_limit hl hu n
  rw [hy] at ht
  have ha : Tendsto (fun N => angle N (U N)) (L : Filter ℕ) (𝓝 0) :=
    moving_angle (d := id) (tendsto_id.mono_left hl) hu
  have hc := (param_analytic 0).continuousAt.tendsto.comp ha
  have hs := (seed_cont (axis_mem TransitArcs.marked.1) n).tendsto.comp ha
  have hd := distinct_pulls hc ht hs (seed_zero n)
  filter_upwards [he,hd,ha.eventually (seed_iter (axis_mem TransitArcs.marked.1) n),
    (eventually_ge_atTop n).filter_mono hl] with N hN hh h₁ h₂
  apply hh
  simp only [comp_apply,initial]
  rw [← iterate_add_apply,show n + (N-n+1) = N+1 by omega,orbit_picture,hN,h₁,
    marks_sq.1,MirrorLine.target]
  ring

end LeanLibrary.CenterHistory
