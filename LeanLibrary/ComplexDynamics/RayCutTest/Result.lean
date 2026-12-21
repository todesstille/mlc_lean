module

public import LeanLibrary.ComplexDynamics.RayCutTest.Test

/-! RayCutTest — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayCutTest

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior LeanLibrary.LeftRay
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)
variable {P A : J → ℂ} {c x y u z : ℂ} {a b t : ℝ} {j n : ℕ}

/-- The compact annulus in Fig. 11 is implemented by individual
avoidance tests, with no regularity requirement on the Jordan boundary. -/
theorem Test.exclude (h : Test P A a) (hc : Continuous P) (hs : SlidingCuts.Sides P)
    (hu : oneAngle (A 1) P) : False := by
  let r := Path.segment a (Real.log 16)
  let H (p : J × J) := upperRay (A p.1) 1 (r p.2)
  let x := upperRay (A 0) 1 a
  have hm (s : J) : r s ∈ Icc a (Real.log 16) := segment_time h.order s
  have hh : Continuous H := by
    let W (p : J × J) := (A p.1,r p.2)
    have hw : Continuous W := (h.moves.comp continuous_fst).prodMk (r.continuous.comp continuous_snd)
    apply continuous_iff_continuousAt.mpr
    intro p
    have hh := joint_upper (u := 1) norm_one (W p)
      ((h.free p.1).trans_le (hm p.2).1)
    exact hh.comp (f := W) (x := p) hw.continuousAt
  have hx : x.im = 0 := real_ray h.real (h.free 0)
  have he : H (0,0) = x := by simp [H,r,x]
  have hr (s : J) : (H (0,s)).im = 0 := real_ray h.real ((h.free 0).trans_le (hm s).1)
  have hi (t s : J) : misses (P t) (H (s,0)) := by simpa [H,r] using h.inner t s
  have ho (t s : J) : misses (P t) (H (s,1)) := by simpa [H,r] using h.outer t s
  have hb (t : J) : |(P t).re| < (H (0,1)).re := by
    have hp := (h.free 0).trans_le h.order
    have hk : 5 < ‖H (0,1)‖ := by simpa [H,r] using far (h.small 0) hp
    have hl : 0 ≤ (H (0,1)).re := by simpa [H,r] using (LeftRay.right hp).1
    rw [← abs_re_eq_norm.mpr (hr 1),abs_of_nonneg hl] at hk
    exact (abs_re_le_norm _).trans_lt ((h.size t).2.trans
      ((by norm_num : (4:ℝ) < 5).trans hk))
  have hn (t s : J) : P t ≠ Path.segment (-x) x s := by
    intro e
    have hlt : ‖x‖ < ‖P t‖ := (h.size t).1
    rw [e] at hlt
    exact hlt.not_ge (middle hx s).2
  obtain ⟨i,s,hc'⟩ := SlidingCuts.crossing hc hs hh hr
    (fun p => h.bottom p.1 _ (hm p.2).1) (fun p => h.top p.1 _ (hm p.2).1)
    hi ho (Path.segment (-x) x).continuous (by simp [he]) (by simp [he])
    (fun s => (middle hx s).1) hn hb
  have he' := avoid_both hc hu (h.free 1) h.order (fun i => h.inner i 1)
    (fun i => h.outer i 1) (fun u hv => h.bottom 1 u hv.1) i (hm s)
  exact hc'.elim he'.1 he'.2

end LeanLibrary.RayCutTest
