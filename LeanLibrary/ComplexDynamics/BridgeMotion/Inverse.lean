module

public import LeanLibrary.ComplexDynamics.BridgeMotion.Domain

/-! Analyticity of the unique bridge and preservation of unit steps. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BridgeMotion

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)

/-- Start of the return with a prescribed endpoint. -/
def start (h : ℂ → ℂ) (a : ℂ) (D : ℝ) (W : ℂ → ℂ) (N n : ℕ) (w : ℂ) :=
  invFunOn (endpoint h a W N n) (allowed h a D W N n) (extended h a W N w + a⁻¹)

include p hn in
theorem start_eq (b : Bridge h a D W N n w z) : start h a D W N n w = z := by
  have he : endpoint h a W N n z = extended h a W N w+a⁻¹ := b.flight.end_eq
  rw [start,← he,(unique p hn n).leftInvOn_invFunOn (reach b)]

include p hn in
theorem start_analytic (b : Bridge h a D W N n w z) :
    AnalyticAt ℂ (start h a D W N n) w := by
  let F := endpoint h a W N n
  let S := allowed h a D W N n
  let J := invFunOn F S
  have hz : S ∈ 𝓝 z := (open_allowed p hn n).mem_nhds (reach b)
  have ha : AnalyticAt ℂ F z := analytic p hn n z (reach b)
  have hi : InjOn F S := unique p hn n
  have he : F z = extended h a W N w+a⁻¹ := b.flight.end_eq
  have hh : AnalyticAt ℂ J (extended h a W N w+a⁻¹) := by
    rw [← he]
    apply (analyticAt_comp_iff_of_deriv_ne_zero ha
      ((TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp ⟨_,hz,hi⟩)).mp
    apply analyticAt_id.congr
    filter_upwards [hz] with t ht using (hi.leftInvOn_invFunOn ht).symm
  exact hh.comp (f := fun t => extended h a W N t + a⁻¹)
    ((p.wide_analytic hn w b.left).fun_add analyticAt_const)

include p hn in
theorem unit_step (b : Bridge h a D W N n w z)
    (hw : w+1 ∈ wide N) (hz : z+1 ∈ wide N) : Bridge h a D W N n (w+1) (z+1) := by
  have hh (i : ℕ) : (liftMap h a)^[i] (extended h a W N (z+1)) =
      (liftMap h a)^[i+1] (extended h a W N z) := by
    rw [p.wide_lift b.right hz,iterate_succ_apply]
  have he : (liftMap h a)^[n+1] (extended h a W N z) = extended h a W N (w+1)+a⁻¹ := by
    rw [iterate_succ_apply',b.flight.end_eq,p.lift.periodic,p.wide_lift b.left hw]
  refine ⟨hw,hz,⟨(hh n).trans he,fun i hi => ?_⟩⟩
  rw [hh]
  rcases hi.eq_or_lt with rfl|ht
  · rw [he]
    simpa only [Int.cast_one,one_div] using
      (theta_translate (a := a) 1).mpr (p.wide_inside hn hw)
  exact b.flight.stays _ ht

include p hn in
theorem local_bridge (b : Bridge h a D W N n w z) :
    ∀ᶠ t in 𝓝 w, Bridge h a D W N n t (start h a D W N n t) := by
  have hz := (open_allowed p hn n).mem_nhds (reach b)
  have ha := analytic p hn n z (reach b)
  have he : endpoint h a W N n z = extended h a W N w+a⁻¹ := b.flight.end_eq
  have hh := regular_image hz ha
    ((TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp ⟨_,hz,unique p hn n⟩)
  rw [he] at hh
  have hc : ContinuousAt (fun t => extended h a W N t + a⁻¹) w :=
    (p.wide_analytic hn w b.left).continuousAt.add continuousAt_const
  filter_upwards [hc hh,(wide_open N).mem_nhds b.left] with t ht ht'
  obtain ⟨hv,he'⟩ := invFunOn_pos ht
  exact ⟨ht',hv.1,he',hv.2⟩

include p hn in
theorem start_regular (b : Bridge h a D W N n w z) : deriv (start h a D W N n) w ≠ 0 := by
  refine (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (start_analytic p hn b)).mp
    ⟨_,local_bridge p hn b,?_⟩
  intro x hx y hy he
  have hh := hx.flight.end_eq
  rw [he,hy.flight.end_eq] at hh
  apply p.wide_unique hn hx.left hy.left
  rw [projected,comp_apply,comp_apply,add_right_cancel hh]

end LeanLibrary.BridgeMotion
