module

public import LeanLibrary.ComplexDynamics.PeriodicWindow.Selected

/-! PeriodicWindow — Uniform. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodicWindow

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

/-- Only need to cover the actual common-subsequence limits of the two arcs. -/
def contains (t : ℂ) (k : ℕ) (p : ℤ) (a b : ℝ) (D : Set ℂ) :=
  ∀ ⦃d u F G⦄, Profile d u (label d p) k t 0 F →
    Profile d u (label d p) (k+1) t 0 G →
    initialSlice F b ⊆ D ∧ finalSlice G (a/2) ⊆ D

theorem uniform (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (hr : ready t (k+1) 0) (hv : (lavaurs t)^[k+1] 0 ∈ K)
    (ho : IsOpen D) (ha : 0 < a) (ha' : a ≤ 2) (hb : 1 ≤ b)
    (hi : contains t k p a b D) :
    ∀ᶠ v in (atTop : Filter ℕ) ×ˢ 𝓝 t, segment k p a b D v.1 v.2 := by
  by_contra hn
  obtain ⟨v,hv',hn'⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  let d (n : ℕ) := (v n).1
  let u (n : ℕ) := (v n).2
  have hh : Tendsto (fun n => height (d n) (u n) (k+1) 0) atTop (𝓝 0) := by
    have hh := height_limit hv'.fst hv'.snd (tendsto_const_nhds (x := (0:ℂ))) hr
    rw [show value t (k+1) 0 = 0 from potential_zero.mpr hv] at hh
    exact hh
  obtain ⟨l,G,hl,hG⟩ := BottcherWindow.extract (θ := label d p)
    hv'.fst hv'.snd (fun _ => direction_norm _) hh
  obtain ⟨m,F,hm,hF⟩ := BottcherWindow.extract hG.times hG.phases hG.unit (precursor hG)
  have he := subprofile hG hm.tendsto_atTop
  have h := hi (d := (d ∘ l) ∘ m) (u := (u ∘ l) ∘ m) hF he
  obtain ⟨n,hs⟩ := (physical ht hp hk hF he ho ha ha' hb h.1 h.2).exists
  exact hn' (l (m n)) hs

theorem in_basin (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (ha : 0 < a) (b : ℝ) : contains t k p a b basin := by
  intro d u F G H H'
  constructor
  · rintro _ ⟨r,hr,rfl⟩
    exact (all_zero ht hp hk H).2.domain _ (real_edge hr.1) (real_ne hp r) 0 hk
  · rintro _ ⟨r,hr,rfl⟩
    exact ((all_zero ht hp (Nat.succ_pos k) H').1
      (real_half ((half_pos ha).trans_le hr))).1 0 (Nat.succ_pos k)

end LeanLibrary.PeriodicWindow
