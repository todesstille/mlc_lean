module

public import LeanLibrary.ComplexDynamics.PeriodicAnchor.Projection

/-! PeriodicAnchor — Entry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicAnchor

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

open LeanLibrary.PeriodicCharts

open LeanLibrary.ChartAttachment

open LeanLibrary.PeriodicWindow

open LeanLibrary.PeriodicWindow LeanLibrary.HornAttraction LeanLibrary.LogarithmicRotation

open LeanLibrary.MarkedProjection LeanLibrary.HornRamification
open LeanLibrary.TransitTranslation LeanLibrary.QuadraticShot
local notation "ω" => (Ultrafilter.of (atTop : Filter ℕ))
variable {d' : ℕ → ℕ} {u' : ℕ → ℂ}

open LeanLibrary.CanonicalRayCharts LeanLibrary.RepellingAccess

/-- Control at a single label gives uniform entry for entire closed arcs of
all greater depths, before the truncating heights are chosen. -/
theorem whole (hp : p ≠ 0) (B : Access) {v : J}
    (ht : Tendsto (fun n => imageLink p n v) atTop (𝓝 0)) (s : ℝ) :
    ∀ᶠ n in atTop, ∀ u, imageLink p n u ∈ B.lobe s := by
  let : LocallyPathConnectedSpace J :=
    (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).locallyPathConnectedSpace ℝ
  have hh := B.whole_family (continuous_link hp 0) (link_free hp 0)
    (fun n => continuous_link hp (n+1)) (carries_link hp 0)
    (fun n => carries_link hp (n+1)) (i := v) (ht.comp (tendsto_add_atTop_nat 1)) s
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (N+1)] with m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  exact hN n (by omega)

theorem reach (hr : 0 ≤ r) (F : ℂ → ℂ) (x : ℂ) :
    E F (r:ℂ) ∈ range (arc F x) := by
  have h : r / (r+1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let v : J := ⟨r / (r+1),div_nonneg hr (by linarith),h.le⟩
  have hn : v ≠ 1 := unitInterval.coe_ne_one.mp h.ne
  have hs : speed v = r := by
    change r / (r+1) / (1-r/(r+1)) = r
    rw [div_eq_iff (sub_ne_zero.mpr h.ne.symm)]
    field_simp
    ring
  exact ⟨v,by rw [arc,ite_eq_right hn,hs]⟩

theorem whole_pair (hp : p ≠ 0) (B : Access) {v : J}
    (ht : Tendsto (fun n => imageLink p n v) atTop (𝓝 0)) (s : ℝ) :
    ∀ᶠ n in atTop, ∀ a b, 0 < a →
      MapsTo mark (pairSet (row p (n+1)) (row p (n+2)) a b) (B.lobe s) := by
  have hh := whole hp B ht s
  filter_upwards [hh,(tendsto_add_atTop_nat 1).eventually hh] with n hn hn' a b ha
  rintro z (⟨r,hr,rfl⟩|hz)
  · obtain ⟨u,hu⟩ := reach hr.1 (row p (n+1)) (node p n)
    dsimp only
    rw [← hu]
    exact hn u
  rcases final_closure (row_step hp (n+1)).1 (half_pos ha) hz with h | ⟨r,hr,rfl⟩
  · rw [h,← arc_one (row p (n+2)) (node p (n+1))]
    exact hn' 1
  obtain ⟨u,hu⟩ := reach ((half_pos ha).le.trans hr) (row p (n+2)) (node p (n+1))
  rw [(row_step hp (n+1)).1.same (real_half ((half_pos ha).trans_le hr))] at hu
  dsimp only
  rw [← hu]
  exact hn' u

end LeanLibrary.PeriodicAnchor
