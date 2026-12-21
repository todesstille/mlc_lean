module

public import LeanLibrary.ComplexDynamics.ChartAttachment.Contact

/-! ChartAttachment — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChartAttachment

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

theorem disjoint_levels (hG : MapsTo G half (escaping t (k+1))) (ha : 0 < a)
    (hz : z ∈ closure (finalSlice G a)) : z ∉ escaping t k := by
  intro he
  have hh := (ready_open t k).2.continuousOn.continuousAt
    ((ready_open t k).1.mem_nhds he.1)
  have hc := (continuous_potential (1/4)).continuousAt.tendsto.comp hh
  obtain ⟨_,hl,r,hr,rfl⟩ := mem_closure_iff_nhds.mp hz _
    (hc.eventually (lt_mem_nhds he.2))
  have hi := (hG (real_half (ha.trans_le hr))).1 k (Nat.lt_succ_self _)
  exact (show 0 < value t k (G r) from hl).ne' (potential_zero.mpr (stays_filled hi))

theorem attaches (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 F) (G' : Profile d u (label d p) (k+1) t 0 G) :
    Extension G (E F 0) := by
  obtain ⟨hi,hc⟩ := all_zero ht hp hk H
  obtain ⟨hg,hg'⟩ := all_zero ht hp (Nat.succ_pos _) G'
  obtain ⟨x,hF⟩ := hc.extension
  obtain ⟨y,hG⟩ := hg'.extension
  obtain ⟨z,⟨r,hr,rfl⟩,hz⟩ := boundary_contact H G' hF hi
  change E F (r:ℂ) ∈ closure (finalSlice G 1) at hz
  have hd := disjoint_levels hg zero_lt_one hz
  have h₀ : r = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) hr.1
    rw [hF.same (real_half h)] at hd
    exact hd (hi (real_half h))
  subst r
  rw [ofReal_zero] at hz
  rcases final_closure hG zero_lt_one hz with hh|⟨s,hs,he⟩
  · rw [hh]; exact hG
  · have hh := last ht hp hk H
    rw [← he] at hh
    exact False.elim (hh (hg (real_half (zero_lt_one.trans_le hs))).1)

theorem marked_chain (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 F) (G' : Profile d u (label d p) (k+1) t 0 G) :
    Extension G (E F 0) ∧ lavaurs t (E G 0) = E F 0 ∧
    ready t k (E F 0) ∧ (lavaurs t)^[k] (E F 0) = 1/2 ∧ E G 0 ≠ E F 0 := by
  have hc := (all_zero ht hp hk H).2
  have hd := attaches ht hp hk H G'
  have hn : (0:ℂ) ≠ off p := by simpa using real_ne hp 0
  refine ⟨hd,(hc.transported hp hk H G' hd zero_edge hn).2,hc.domain _ zero_edge hn,
    to_cusp ht hp hk H,?_⟩
  intro he
  have hh := (all_zero ht hp (Nat.succ_pos _) G').2.domain _ zero_edge hn
  rw [he] at hh
  exact last ht hp hk H hh

end LeanLibrary.ChartAttachment
