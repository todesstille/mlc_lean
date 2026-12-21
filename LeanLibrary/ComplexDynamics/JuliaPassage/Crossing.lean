module

public import LeanLibrary.ComplexDynamics.JuliaPassage.Sizes

/-! JuliaPassage — Crossing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.JuliaPassage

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

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry
variable {P : ℕ → J → ℂ} {d : ℕ → ℕ} {u v w : ℕ → ℂ} {x y z : ℂ}
variable {R B : ℝ} {j : ℕ} {S : Set ℂ}

theorem Setup.eventual (h : Setup j R B) (hd : Tendsto d atTop atTop)
    (hu : Tendsto u atTop (𝓝 x)) (hR : ‖x‖ < R)
    (hp : near P (frontier K))
    (h₀ : Tendsto (fun n => P n 0) atTop (𝓝 y)) (hy : y ∈ frontier K) (hi : y.im ≠ 0)
    (h₁ : Tendsto (fun n => P n 1) atTop (𝓝 z)) (hz : z ∈ frontier K) (hg : z.im ≠ 0) :
    ∀ᶠ n in atTop, Test (P n) (plane (d n) ∘ sweep (u n) (d n)) (start j (d n)) := by
  have ha := ((start_small j).comp hd).eventually
    (gt_mem_nhds (Real.log_pos (by norm_num : (1:ℝ) < 16)))
  have hn := (tendsto_natCast_atTop_atTop.comp hd).eventually (eventually_gt_atTop R)
  filter_upwards [hd.eventually h.cut,h.tip hd hp,h.edge hd h₀ hy hi,h.edge hd h₁ hz hg,
    hp.bracket hd j,sweep_bound hd hu hR h.hb,hd.eventually (small_parameters R),ha,hn]
    with n hf ht hb he hh hs hm hr hn'
  have eq : (plane (d n) ∘ sweep (u n) (d n)) 0 = reference (d n) := by
    rw [reference_eq]; simp [sweep,sample]
  refine ⟨cont hn' hs,?_,fun s => hm _ (hs s),
    fun s => hf _ (mem_ball_zero_iff.mpr ((hs s).trans_lt h.hr)),le_of_lt hr,
    fun t s => ht t _ (hs s),?_,fun s => hb _ (hs s),fun s => he _ (hs s)⟩
  · rw [eq];simp [reference,pow_two]
  · rw [eq]; exact hh

theorem no_cross (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 x))
    (hp : near P (frontier K)) (hc : ∀ᶠ n in atTop, Continuous (P n))
    (ho : ∀ᶠ n in atTop, oneAngle (plane (d n) (u n)) (P n))
    (h₀ : Tendsto (fun n => P n 0) atTop (𝓝 y)) (hy : y ∈ frontier K) (hi : y.im < 0)
    (h₁ : Tendsto (fun n => P n 1) atTop (𝓝 z)) (hz : z ∈ frontier K) (hg : 0 < z.im) :
    False := by
  let R := ‖base‖ + ‖x‖ + 1
  obtain ⟨j,hj⟩ := cutoff (R+1)
  have he : Setup j R (R+1) :=
    ⟨by unfold R; linarith [norm_nonneg x],lt_add_one _,hj⟩
  have hs := he.eventual hd hu (by unfold R; linarith [norm_nonneg base])
    hp h₀ hy hi.ne h₁ hz hg.ne'
  obtain ⟨n,ht,hc',ho',h₀',h₁'⟩ := (hs.and (hc.and (ho.and
    (((continuous_im.tendsto _).comp h₀).eventually (gt_mem_nhds hi) |>.and
    (((continuous_im.tendsto _).comp h₁).eventually (lt_mem_nhds hg)))))).exists
  exact ht.exclude hc' ⟨h₀',h₁'⟩ (by simpa [sweep] using ho')

end LeanLibrary.JuliaPassage
