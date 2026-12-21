module

public import LeanLibrary.ComplexDynamics.RayClock.Period

/-! RayClock — Order. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayClock

open Complex Function Set Filter Metric Topology
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.MeridianArc LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase

variable {E : Type*} [TopologicalSpace E] {S : Set E} {x : E} {f g : E → ℂ}
variable {c z w u : ℂ} {n q m : ℕ} {a b h r : ℝ} {γ : ℝ → ℂ}

variable {G : ℕ → E → ℂ} {y : E}

open LeanLibrary.RayDescent LeanLibrary.PrimaryRayPeriod
variable {i j : ℕ} {v : ℂ}

theorem match_power (hu : periodicDirection q u) (hz : marked c u z)
    (hw : marked c u w) (he : (quadraticMap c)^[i] z = (quadraticMap c)^[j] w) :
    squareIter i u = squareIter j u := by
  have hh {x : ℂ} (hx : marked c u x) (k : ℕ) :
      potential c 0 < 2^k * potential c x := by
    refine hx.1.trans_le (le_mul_of_one_le_left ?_ (one_le_pow₀ (by norm_num)))
    exact Polynomial.dynamicalGreen_nonneg (by simp) _
  have h₁ := upper_iterate hu.1 hz.1 i
  have h₂ := upper_iterate hu.1 hw.1 j
  rw [hz.2] at h₁
  rw [hw.2] at h₂
  exact (separate (iterated_direction hu i).1 (iterated_direction hu j).1 (hh hz i) (hh hw j)
    (h₁.symm.trans (he.trans h₂))).1

theorem clock_order (hq : 0 < q) (hu : exactDirection q u)
    (he : squareIter i u = squareIter j u) (hi : i ≤ j) (hj : j < i+q) : i = j := by
  by_contra hn
  apply (exact_steps hq hu i).2 (j-i) (by omega) (by omega)
  rw [← power_add,Nat.sub_add_cancel hi,he]

/-- At the last fundamental segment, a shift smaller than one period
must vanish. This is the angular step in Kapiamba (v1), Lemma 6.9. -/
theorem terminal_step (hq : 0 < q) (hu : exactDirection q u)
    (hz : marked c u z) (hw : marked c u w)
    (he : (quadraticMap c)^[q+i] z = (quadraticMap c)^[j] w)
    (hi : i < j+q) (hj : j < i+q) :
    i = j ∧ (quadraticMap c)^[q] z = w := by
  rw [add_comm,iterate_add_apply] at he
  have ha := advance hu.1 hz
  have hb := match_power hu.1 ha hw he
  have hh : i = j := by
    rcases le_total i j with hl|hl
    · exact clock_order hq hu hb hl hj
    exact (clock_order hq hu hb.symm hl hi).symm
  subst j
  have hd := ha.2
  rw [height_eq (show meet c ((quadraticMap c)^[q] z) w from ⟨i,he⟩),hw.2] at hd
  exact ⟨rfl,hd.symm⟩

end LeanLibrary.RayClock
