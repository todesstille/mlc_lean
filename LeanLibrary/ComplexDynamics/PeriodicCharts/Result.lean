module

public import LeanLibrary.ComplexDynamics.PeriodicCharts.Transport

/-! PeriodicCharts — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicCharts

open Complex Function Set Filter Metric Topology

open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential
open LeanLibrary.ReturnHeights LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.HighUniformization
open LeanLibrary.HighSeriesLimit LeanLibrary.Tuning.Variation
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections
open LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake LeanLibrary.ClosedWake
open LeanLibrary.OuterBridge LeanLibrary.PeriodicEdges LeanLibrary.ExitPhase


open LeanLibrary.RightAccess LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn
open LeanLibrary.HighInjectivity LeanLibrary.CuspInterior
open LeanLibrary.TransitOrigin LeanLibrary.FlightVariation LeanLibrary.FlightTransport
local notation "J" => unitInterval
local notation "K" => filled (1/4)

open LeanLibrary.RayCutTest LeanLibrary.CriticalSymmetry

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LavaursCapture LeanLibrary.BasinTransit
local notation "Q" => quadraticMap (1/4)

open LeanLibrary.TransitWindow LeanLibrary.HighPotential LeanLibrary.JuliaLevels
variable {c e z x w t : ℂ} {n k m j : ℕ} {a b r h : ℝ} {F : ℂ → ℂ}
variable {d : ℕ → ℕ} {u v θ : ℕ → ℂ}

open LeanLibrary.BottcherWindow

open LeanLibrary.PathLimits
variable {P : ℕ → J → ℂ} {S : Set ℂ}

open LeanLibrary.ExitAngle

open LeanLibrary.FirstExitChart

variable {D : Set ℂ} {y : ℂ} {R : ℝ} {G : ℂ → ℂ}

open LeanLibrary.ReturnUniformization

variable {A : J → ℂ} {W : ℕ → J → ℂ}

open LeanLibrary.LavaursBoundary

open LeanLibrary.CuspChart

open scoped ComplexConjugate
open LeanLibrary.MirrorLine

open LeanLibrary.TransitStrip

local notation "E" => extendFrom half

open LeanLibrary.CuspAccess

open LeanLibrary.SuccessiveCharts

local notation "Δ" => IncomingBasin.gap

open LeanLibrary.IncomingCompactness

open LeanLibrary.TransitEnds

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
variable {A : J → ℂ}

open LeanLibrary.TransitPullback

open LeanLibrary.LavaursAccess

variable {p : ℤ}
local notation "off" => CuspChart.offset

theorem all_heights (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t h F) :
    MapsTo F half (escaping t k) ∧ ∀ w ∈ half, value t k (F w) = h + w.re := by
  cases k with
  | zero => omega
  | succ k =>
    by_cases hz : k = 0
    · subst k
      exact first_component (a := (p:ℝ)) H
    obtain ⟨l,G,hl,hg⟩ := BottcherWindow.extract H.times H.phases H.unit (precursor H)
    have hG : Profile (d ∘ l) (u ∘ l) (label (d ∘ l) p) k t 0 G := hg
    obtain ⟨hi,hc⟩ := all_zero ht hp (Nat.pos_of_ne_zero hz) hG
    exact adjacent hG (subprofile H hl.tendsto_atTop)
      (hc.secure hp (Nat.pos_of_ne_zero hz)) (fun _ => period p _) hi

theorem label_limit (hd : Tendsto d atTop atTop) (p : ℤ) (k : ℕ) :
    Tendsto (fun n => outAngle (d n) k (label d p n)) atTop (𝓝 1) := by
  have hh : Tendsto (fun n => firstAngle (d n+1)) atTop (𝓝 0) := by
    refine ((angle_scale hd).div_atTop (power_limit hd)).congr ?_
    intro i
    exact mul_div_cancel_left₀ _ (pos_factor _ _).ne'
  have hc : Continuous direction := by unfold direction;fun_prop
  have he := (hc.tendsto _).comp (hh.const_mul (p:ℝ))
  rw [mul_zero,show direction 0 = 1 by simp [direction]] at he
  exact he.congr (fun i => (returns_angle (period p (d i)) k).symm)

theorem parametrization (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t h F) (hw : w ∈ half) :
    BijOn F half (connectedComponentIn (above t k h) (F w)) ∧
      EqOn ((lavaurs t)^[k] ∘ F) (output 1 h) half :=
  uniformize H hk hw ((all_heights ht hp hk H).1 hw).1 (label_limit H.times p k)

theorem Closed.value_on_edge (H : Closed p t k F)
    (hv : ∀ z ∈ half, value t k (F z) = 0 + z.re)
    (hw : w ∈ edge) (hn : w ≠ off p) :
    value t k (E F w) = w.re := by
  obtain ⟨_,he⟩ := H.extension
  have hc := (ready_open t k).2.continuousOn.continuousAt
    ((ready_open t k).1.mem_nhds (H.domain _ hw hn))
  have hl := (continuous_potential (1/4)).continuousAt.tendsto.comp
    (hc.tendsto.comp (he.finite _ hw))
  have := mem_closure_iff_nhdsWithin_neBot.mp (edge_closure hw)
  refine tendsto_nhds_unique hl ((tendsto_nhdsWithin_of_tendsto_nhds
    (continuous_re.tendsto w)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (zero_add _).symm.trans (hv z hz).symm

end LeanLibrary.PeriodicCharts
