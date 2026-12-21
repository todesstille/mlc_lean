module

public import LeanLibrary.ComplexDynamics.TransitFlip.Angles

/-! TransitFlip — Obstruction. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitFlip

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

open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.BasinTransit
open LeanLibrary.RealPassage LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit
open LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion
variable {d r : ℕ → ℕ} {u v : ℕ → ℂ} {w t s z : ℂ} {j : ℕ}

open LeanLibrary.MiddleIterates LeanLibrary.TransitWindow LeanLibrary.BottcherWindow LeanLibrary.HighPotential LeanLibrary.JuliaPassage

variable {d : ℕ → ℕ} {u : ℕ → ℂ} {ρ α : ℕ → ℝ} {t : ℂ}

open LeanLibrary.SmallAngularAccess LeanLibrary.LavaursCapture LeanLibrary.ExitAngle LeanLibrary.FirstExitChart

variable {q l : ℕ → ℕ} {m : ℕ}

theorem opposite (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hq : Tendsto q atTop atTop)
    (hl : Tendsto l atTop atTop)
    (hr : Tendsto (fun i => d i + 1 - l i) atTop atTop)
    (hs : Tendsto (fun i => q i - l i) atTop atTop)
    {a : ℝ} (ha : 0 < a) (hh : Tendsto (fun i => (2:ℝ)^(l i)*ρ i) atTop (𝓝 a))
    (hw : Tendsto (fun i => upperRay (plane (d i) (u i))
      (-direction (firstAngle (q i)/2)) (ρ i)) atTop (𝓝 (1/2))) : False := by
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hl
  have h₀ : Tendsto ρ atTop (𝓝 0) := by
    refine (hh.div_atTop hp).congr fun i => ?_
    rw [comp_apply,mul_div_cancel_left₀ _ (by positivity)]
  have he := ((scale hq).div_const 2).div_atTop (large hs ha hh)
  refine no_half_turn hd hu h₀ (large hr ha hh) (α := fun i => firstAngle (q i)/2) ?_ hw
  refine he.congr fun i => ?_
  rw [mul_div_assoc,mul_div_mul_left _ _ (by positivity)]

def flips (d q : ℕ → ℕ) (j m : ℕ) : Prop :=
  ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
    Tendsto (fun i => d i + 1 - r i) atTop atTop ∧
    Tendsto (fun i => q i - (d i + 1 - r i)) atTop atTop ∧
    ∀ᶠ i in atTop, ∃ a : ℕ, r i + (d i+1)*j + m + 1 = (a+1)*q i

/-- The exit height is positive and finite at level j+1. A half-turn in
the middle of the last transit is incompatible with this exit. -/
theorem obstruction (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hq : Tendsto q atTop atTop) (hs : flips d q j m)
    (hv : Tendsto v atTop (𝓝 w))
    (hray : ∀ᶠ i in atTop, ∃ a : ℝ, potential (plane (d i) (u i)) 0 < a ∧
      v i = upperRay (plane (d i) (u i)) (labelAt (q i) m) a)
    (he : w ∈ escaping t (j+1)) : False := by
  obtain ⟨r,hr,hl,hs',hb⟩ := hs
  let c i := plane (d i) (u i)
  let x i := (pass (d i) (u i))^[j] (v i)
  let y i := (quadraticMap (c i))^[r i] (x i)
  have hj : ready t j w := fun k hk => he.1 k (by omega)
  have h₁ := LavaursCapture.iterates hd hu hv hj
  have h₂ : Tendsto y atTop (𝓝 (1/2)) :=
    midpoint hd hr hl hu h₁ (he.1 j (Nat.lt_succ_self j))
  let a i := potential (c i) (y i)
  have hy (i : ℕ) : y i = (quadraticMap (c i))^[r i + (d i+1)*j] (v i) := by
    simp only [y,x,pass,← iterate_mul,iterate_add_apply,c]
  have hh : Tendsto (fun i => (2:ℝ)^(d i+1-r i)*a i) atTop (𝓝 (value t (j+1) w)) := by
    refine (height_limit hd hu hv he.1).congr' ?_
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
    have hi' := Nat.sub_pos_iff_lt.mp hi
    rw [show a i = _ from congrArg (potential (c i)) (hy i),quadratic_height,
      ← mul_assoc,← pow_add,TransitWindow.height,TransitWindow.factor]
    rw [show d i+1-r i+(r i+(d i+1)*j) = (d i+1)*(j+1) by rw [Nat.mul_succ];omega]
  have ht : Tendsto (fun i => d i + 1 - (d i + 1 - r i)) atTop atTop := by
    refine hr.congr' ?_
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
    omega
  apply opposite hd hu hq hl ht hs' he.2 hh
  refine h₂.congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 1),hray,hb] with i hi ha h
  obtain ⟨b,hb',hv'⟩ := ha
  have hn : ‖labelAt (q i) m‖ = 1 := direction_norm _
  have hx : y i = upperRay (c i) (-direction (firstAngle (q i)/2))
      (2^(r i+(d i+1)*j)*b) := by
    rw [hy,hv',upper_iterate hn hb',flip_at hi h]
  have hu' : a i = 2^(r i+(d i+1)*j)*b := by
    unfold a
    rw [hy,quadratic_height,hv',upper_height hn hb']
  rw [hu',hx]

end LeanLibrary.TransitFlip
