module

public import LeanLibrary.ComplexDynamics.PeriodicWindow.Uniform

/-! PeriodicWindow — Thick. -/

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

theorem thick (ht : t.im = 0) (hp : p ≠ 0) (hk : 0 < k)
    (H : Profile d u (label d p) k t 0 F) (G' : Profile d u (label d p) (k+1) t 0 G)
    (ho : IsOpen D) (hne : Dᶜ.Nonempty) (ha : 0 < a) (hb : 1 ≤ b)
    (hi : contains t k p a b D) :
    ∃ r > (0:ℝ), initialSlice F b ⊆ {z | r < infDist z Dᶜ} ∧
      finalSlice G (a/2) ⊆ {z | r < infDist z Dᶜ} := by
  obtain ⟨h₁,h₂⟩ := hi H G'
  obtain ⟨_,hF⟩ := (all_zero ht hp hk H).2.extension
  have hc := (initial_compact hF b).isClosed.union
    (isClosed_closure (s := finalSlice G (a/2)))
  have hu : initialSlice F b ∪ closure (finalSlice G (a/2)) ⊆ D ∩ K := by
    obtain ⟨h₁',h₂'⟩ := in_basin ht hp hk ha b H G'
    have hh : initialSlice F b ∪ finalSlice G (a/2) ⊆ D ∩ K :=
      subset_inter (union_subset h₁ h₂) ((union_subset h₁' h₂').trans (fun _ hw => stays_filled hw))
    refine Subset.trans ?_ hh
    intro z hz
    rcases hz with h|h
    · exact Or.inl h
    rcases final_closure (attaches ht hp hk H G') (half_pos ha) h with h|h
    · exact Or.inl ⟨0,⟨le_rfl,zero_le_one.trans hb⟩,by simp [h]⟩
    exact Or.inr h
  have hK := (filled_compact (1/4)).inter_right hc
  obtain ⟨r,hr,h⟩ := hK.exists_forall_le' (continuous_infDist_pt Dᶜ).continuousOn
    (a := 0) (fun z hz => (infDist_pos_iff_notMem_closure hne).mp
      (by rw [ho.isClosed_compl.closure_eq];exact fun he => he (hu hz.2).1))
  have hs : initialSlice F b ∪ closure (finalSlice G (a/2)) ⊆ {z | r/2 < infDist z Dᶜ} :=
    fun z hz => (half_lt_self hr).trans_le (h z ⟨(hu hz).2,hz⟩)
  exact ⟨_,half_pos hr,subset_union_left.trans hs,subset_closure.trans (subset_union_right.trans hs)⟩

end LeanLibrary.PeriodicWindow
