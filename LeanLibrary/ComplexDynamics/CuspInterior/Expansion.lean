module

public import LeanLibrary.ComplexDynamics.IncomingBasin.Result

/-! The full interior and the incoming petal. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspInterior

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

def growth (c w : ℂ) (n : ℕ) := ‖deriv ((quadraticMap c)^[n]) w‖

theorem bounded (hw : w ∈ interior (filled c)) :
    BddAbove (range (growth c w)) := by
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
  obtain ⟨C,hC⟩ := (filled_compact c).exists_bound_of_continuousOn continuousOn_id
  refine ⟨C/(r/2),?_⟩
  rintro _ ⟨n,rfl⟩
  apply norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
    ((differentiable_quadraticMap c).iterate n).diffContOnCl
  intro z hz
  exact hC _ ((filled_iter_iff c z n).mpr (hi ((mem_sphere.mp hz).trans_lt (half_lt_self hr))))

theorem growth_step (c w : ℂ) (n : ℕ) : growth c w (n+1) =
    2 * ‖(quadraticMap c)^[n] w‖ * growth c w n := by
  rw [growth,growth,iterate_succ',deriv_comp w ((differentiable_quadraticMap c) _)
    (((differentiable_quadraticMap c).iterate n) _),deriv_quadraticMap,norm_mul,norm_mul]
  norm_num

theorem on_circle (hw : w ∈ interior (filled c))
    (h : ∀ n : ℕ, 1/2 ≤ ‖(quadraticMap c)^[n] w‖) :
    Tendsto (fun n => ‖(quadraticMap c)^[n] w‖) atTop (𝓝 (1/2)) := by
  have hm : Monotone (growth c w) := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [growth_step]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [h n])
  have hp (n : ℕ) : 1 ≤ growth c w n := by
    apply le_trans _ (hm (Nat.zero_le n))
    simp [growth]
  have hc := bounded hw
  have hs : 1 ≤ ⨆ n, growth c w n := (hp 0).trans (le_ciSup hc 0)
  have ht := tendsto_atTop_ciSup hm hc
  have he := ((ht.comp (tendsto_add_atTop_nat 1)).div ht (by linarith)).div_const 2
  rw [div_self (by linarith : (⨆ n, growth c w n) ≠ 0)] at he
  refine he.congr fun n => ?_
  simp only [comp_apply,Pi.div_apply,growth_step]
  rw [mul_div_cancel_right₀ _ (by linarith [hp n] : growth c w n ≠ 0)]
  ring

end LeanLibrary.CuspInterior
