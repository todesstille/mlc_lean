module

public import LeanLibrary.ComplexDynamics.MarkedProjection.Thickening

/-! MarkedProjection — Neighborhood. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedProjection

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

theorem neighborhood (hp : p ≠ 0) (hk : 2 ≤ k) (ha : 0 < a) (b : ℝ)
    (H : Profile d u (label d p) k (-1) 0 F)
    (H' : Profile d u (label d p) (k+1) (-1) 0 G) :
    ∃ V, IsOpen V ∧ V ⊆ basin ∧ InjOn mark V ∧
      ∃ δ > (0:ℝ), Metric.thickening δ (initialSlice F b ∪ finalSlice G a) ⊆ V := by
  have ht : (-1:ℂ).im = 0 := by simp
  have hk' : 0 < k := by omega
  obtain ⟨_,hF⟩ := (all_zero ht hp hk' H).2.extension
  have hG := (marked_chain ht hp hk' H H').1
  let S := initialSlice F b ∪ closure (finalSlice G a)
  have he : S ⊆ rayPiece F ∪ rayPiece G := by
    rintro z (⟨r,hr,rfl⟩|h)
    · left
      rcases eq_or_lt_of_le hr.1 with h|h
      · subst r; simp [rayPiece]
      · dsimp only
        rw [extendFrom_extends H.analytic.continuousOn _ (real_half h)]
        exact Or.inr ⟨_,⟨r,h,rfl⟩,rfl⟩
    · rcases final_closure hG ha h with h' | ⟨r,hr,rfl⟩
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inr ⟨_,⟨r,ha.trans_le hr,rfl⟩,rfl⟩)
  have hs : ∀ w ∈ S, w ∈ basin ∧ mark w ≠ 1 ∧ deriv mark w ≠ 0 := by
    intro w hw
    rcases he hw with h | h
    · exact regular_mark (piece_stop hp ht hk' H h) hk' (nonescaping k).2
    · exact regular_mark (piece_stop hp ht (Nat.succ_pos _) H' h) (Nat.succ_pos _) (nonescaping _).2
  have hi : S ⊆ basin := fun w hw => (hs w hw).1
  have hc : IsCompact S := (filled_compact _).of_isClosed_subset
    ((initial_compact hF b).isClosed.union isClosed_closure) (fun _ hw => stays_filled (hi hw))
  obtain ⟨V,ho,hV,hb,hm⟩ := thickening hc hi ((combined hp ht hk H H').mono he)
    (fun _ hw => (hs _ hw).2.2)
  obtain ⟨δ,hδ,hd⟩ := hc.exists_thickening_subset_open ho hV
  refine ⟨V,ho,hb,hm,δ,hδ,?_⟩
  intro z hz
  obtain ⟨w,hw,hh⟩ := Metric.mem_thickening_iff.mp hz
  exact hd (Metric.mem_thickening_iff.mpr ⟨w,hw.imp id (fun he => subset_closure he),hh⟩)

def patch (k : ℕ) (p : ℤ) (a b δ : ℝ) (n : ℕ) (u : ℂ) :=
  ∃ D, IsOpen D ∧ PeriodicWindow.segment k p a b D n u ∧
    Metric.thickening δ D ⊆ basin ∧ InjOn mark (Metric.thickening δ D)

theorem eventually_patch (hp : p ≠ 0) (hk : 2 ≤ k) (ha : 0 < a) (ha' : a ≤ 2) (hb : 1 ≤ b)
    (H : Profile d u (label d p) k (-1) 0 F)
    (H' : Profile d u (label d p) (k+1) (-1) 0 G) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, patch k p a b δ (d n) (u n) := by
  obtain ⟨V,ho,hb',hm,δ,hδ,hv⟩ := neighborhood hp hk (half_pos ha) b H H'
  let S := initialSlice F b ∪ finalSlice G (a/2)
  let D := Metric.thickening (δ/2) S
  have hs := Metric.self_subset_thickening (half_pos hδ) S
  have hd : Metric.thickening (δ/2) D ⊆ V :=
    (Metric.thickening_thickening_subset _ _ _).trans (by rw [add_halves]; exact hv)
  refine ⟨δ/2,half_pos hδ,?_⟩
  have hh := physical (by simp) hp (by omega) H H' (D := D) Metric.isOpen_thickening ha ha' hb
    (subset_union_left.trans hs) (subset_union_right.trans hs)
  exact hh.mono fun _ h => ⟨D,Metric.isOpen_thickening,h,hd.trans hb',hm.mono hd⟩

end LeanLibrary.MarkedProjection
