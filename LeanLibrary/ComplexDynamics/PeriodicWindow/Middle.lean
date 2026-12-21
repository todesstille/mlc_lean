module

public import LeanLibrary.ComplexDynamics.ChartAttachment.Result

/-! Two consecutive physical height scales for periodic labels, as in Kapiamba (v1), Proposition 6.4. -/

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

/-- The selected components are allowed to depend on the subsequence. -/
theorem middle (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 F) (G' : Profile d u (label d p) (k+1) t 0 G)
    (hS : Limit (SuccessiveCharts.join d u (label d p) k) S) :
    S ⊆ initialSlice F 1 ∪ finalSlice G 1 := by
  obtain ⟨hi,hc⟩ := all_zero ht hp hk H
  obtain ⟨x,hF⟩ := hc.extension
  have hG := attaches ht hp hk H G'
  have ho : (1:ℂ) ∈ half := by simp [half]
  have hv : F 1 ∈ visible t k (k+1) (0+1) 1 :=
    ⟨k,⟨le_rfl,Nat.le_succ k⟩,hi ho,fun e => False.elim (Nat.succ_ne_self k e.symm),
      fun _ => by rw [H.final_value ho (hi ho).1]; simp⟩
  have hm := (between H G').closure H.times H.phases hS
    (Eventually.of_forall fun i => continuous_join (H.unit i))
    (Eventually.of_forall fun i => along_join (H.unit i))
    (.inr ⟨_,(ends_mem H G' hS).1,hv⟩)
  have he := (initial_compact hF 1).isClosed
  have hu : S ⊆ initialSlice F 1 ∪ closure (finalSlice G 1) := by
    refine hm.trans (closure_minimal ?_ (he.union isClosed_closure))
    intro z hz
    rcases visible_slice H G' hS hz with ⟨r,hr,hr',rfl⟩|⟨r,hr,rfl,_⟩
    · exact Or.inl ⟨r,⟨hr.le,hr'⟩,hF.same (real_half hr)⟩
    exact Or.inr (subset_closure ⟨r,hr,rfl⟩)
  intro z hz
  rcases hu hz with h|h
  · exact Or.inl h
  rcases final_closure hG zero_lt_one h with rfl|h
  · exact Or.inl ⟨0,⟨le_rfl,zero_le_one⟩,by simp⟩
  exact Or.inr h

theorem on_segment (H : Profile d u θ k t 0 F) (ho : IsOpen D) (ha : 0 < a)
    (h : ∀ r ∈ Icc a b, F (r:ℂ) ∈ D) :
    ∀ᶠ i in atTop, ∀ r ∈ Icc a b, frame d u θ k i (r:ℂ) ∈ D := by
  let T := (fun r : ℝ => (r:ℂ)) '' Icc a b
  have ht : IsCompact T := isCompact_Icc.image continuous_ofReal
  have hu : ∀ᶠ i in atTop, ∀ z ∈ T, frame d u θ k i z ∈ D := by
    apply compact_eventually (P := fun i z => frame d u θ k i z ∈ D) ht
    rintro _ ⟨r,hr,rfl⟩
    have hz := real_half (ha.trans_le hr.1)
    have hh := JointTransit.joint (f := frame d u θ k) (fun _ hv => H.moving hz hv)
    exact hh.eventually (ho.mem_nhds (h r hr))
  exact hu.mono fun _ hi r hr => hi _ (mem_image_of_mem _ hr)

end LeanLibrary.PeriodicWindow
