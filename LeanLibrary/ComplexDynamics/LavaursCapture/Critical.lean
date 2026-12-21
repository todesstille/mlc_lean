module

public import LeanLibrary.ComplexDynamics.LavaursCapture.Trap

/-! LavaursCapture — Critical. -/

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

theorem ready_open (t : ℂ) (k : ℕ) : IsOpen {w | ready t k w} ∧
    DifferentiableOn ℂ ((lavaurs t)^[k]) {w | ready t k w} := by
  induction k with
  | zero =>
    exact ⟨by simp [ready],differentiable_id.differentiableOn⟩
  | succ k ih =>
    rw [show {w | ready t (k+1) w} = {w | ready t k w} ∩ ((lavaurs t)^[k] ⁻¹' basin) by
      ext w
      exact ⟨fun h => ⟨fun i hi => h i (by omega),h k (by omega)⟩,
        fun h i hi => (lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
          (h.1 i) (fun he => he.symm ▸ (show (lavaurs t)^[k] w ∈ basin from h.2))⟩]
    constructor
    · refine isOpen_iff_mem_nhds.mpr fun w hw => inter_mem (ih.1.mem_nhds hw.1) ?_
      exact (ih.2.continuousOn.continuousAt (ih.1.mem_nhds hw.1)).preimage_mem_nhds
        (basin_open.mem_nhds hw.2)
    rw [iterate_succ']
    exact (JointTransit.analytic t).differentiableOn.comp
      (ih.2.mono inter_subset_left) (fun _ hw => hw.2)

theorem critical_derivative (t : ℂ) : deriv (lavaurs t) 0 = 0 := by
  have hb : (0:ℂ) ∈ basin := incoming_iff.mp ⟨0,origin⟩
  refine tendsto_nhds_unique ((derivatives t).tendsto_at hb)
    (tendsto_const_nhds.congr (fun n => ?_))
  rw [pass,iterate_succ,deriv_comp _ (((differentiable_quadraticMap _).iterate n) _)
    ((differentiable_quadraticMap _) _),deriv_quadraticMap,mul_zero,mul_zero]

theorem critical_iterate (hk : 0 < k) (hr : ready t k 0) :
    deriv ((lavaurs t)^[k]) 0 = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    have hh : ready t k (lavaurs t 0) := by
      intro i hi
      rw [← iterate_succ_apply]
      exact hr _ (by omega)
    have hd := (ready_open t k).2.differentiableAt ((ready_open t k).1.mem_nhds hh)
    rw [iterate_succ,deriv_comp _ hd ((JointTransit.analytic t 0 (hr 0 hk)).differentiableAt),
      critical_derivative,mul_zero]

end LeanLibrary.LavaursCapture
