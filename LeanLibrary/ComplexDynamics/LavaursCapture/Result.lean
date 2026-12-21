module

public import LeanLibrary.ComplexDynamics.LavaursCapture.Critical

/-! LavaursCapture — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LavaursCapture

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

open LeanLibrary.BasinTransit

open LeanLibrary.IncomingBasin LeanLibrary.ExteriorLogarithm LeanLibrary.InteriorRooms
open LeanLibrary.TrappedReturn

open LeanLibrary.CuspInterior

open LeanLibrary.JointTransit

theorem inward (hr : ready t k w) (hf : (lavaurs t)^[k] w = w)
    (hd : ‖deriv ((lavaurs t)^[k]) w‖ < 1) :
    ∃ r > 0, (∀ z ∈ closedBall w r, ready t k z) ∧
      MapsTo ((lavaurs t)^[k]) (closedBall w r) (interior (closedBall w r)) := by
  let f := (lavaurs t)^[k]
  have ho := (ready_open t k).1.mem_nhds hr
  have hc := continuousAt_dslope_same.mpr ((ready_open t k).2.differentiableAt ho)
  have he : ∀ᶠ z in 𝓝 w, ‖dslope f w z‖ < 1 := by
    refine hc.norm.eventually (gt_mem_nhds ?_)
    simpa only [dslope_same] using hd
  obtain ⟨R,hR,hh⟩ := Metric.mem_nhds_iff.mp
    (he.and (show ∀ᶠ z in 𝓝 w, ready t k z from ho))
  have hs := (closedBall_subset_ball (x := w) (half_lt_self hR)).trans hh
  refine ⟨R/2,half_pos hR,fun _ hz => (hs hz).2,?_⟩
  intro z hz
  apply ball_subset_interior_closedBall
  rw [mem_ball,dist_eq_norm]
  have ht := sub_smul_dslope f w z
  rw [smul_eq_mul] at ht
  change ‖f z-w‖ < _
  have hx : f z - w = (z-w)*dslope f w z := by rw [ht];exact congrArg (f z - ·) hf.symm
  rw [hx,norm_mul]
  have hy : ‖z-w‖ ≤ R/2 := by simpa [mem_closedBall,dist_eq_norm] using hz
  exact (mul_le_mul_of_nonneg_right hy (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_right (half_pos hR) (hs hz).1)

theorem attracting (hk : 0 < k) (hr : ready t k w) (hf : (lavaurs t)^[k] w = w)
    (hd : ‖deriv ((lavaurs t)^[k]) w‖ < 1)
    (ha : ∀ r > 0, ∃ j, ready t j 0 ∧ (lavaurs t)^[j] 0 ∈ ball w r) :
    ∃ r > 0, ∀ᶠ n : ℕ in atTop, MapsTo (plane n) (ball t r) mandelbrotSet := by
  obtain ⟨r,hr',hh,hi⟩ := inward hr hf hd
  obtain ⟨j,hj,he⟩ := ha r hr'
  exact uniform_trap (K := closedBall w r) (k := k) (j := j)
    ⟨isCompact_closedBall _ _,hk,hh,hi,hj,ball_subset_interior_closedBall he⟩

theorem critical_return (hk : 0 < k) (ht : t ∈ domain k) (he : visit k t = 0) :
    ∃ r > 0, ∀ᶠ n : ℕ in atTop, MapsTo (plane n) (ball t r) mandelbrotSet := by
  have hr : ready t k 0 := ht
  refine attracting hk hr he (by rw [critical_iterate hk hr,norm_zero];exact zero_lt_one) ?_
  exact fun r h => ⟨0,fun _ i => False.elim (by omega),mem_ball_self h⟩

end LeanLibrary.LavaursCapture
