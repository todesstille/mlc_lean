module

public import LeanLibrary.ComplexDynamics.MarkedProjection.Access

/-! MarkedProjection — Thickening. -/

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

theorem combined (hp : p ≠ 0) (ht : t.im = 0) (hk : 2 ≤ k)
    (H : Profile d u (label d p) k t 0 F) (H' : Profile d u (label d p) (k+1) t 0 G) :
    InjOn mark (rayPiece F ∪ rayPiece G) := by
  have hn {x y : ℂ} (hx : x ∈ rayPiece F) (hy : y ∈ rayPiece G) : mark x ≠ mark y := by
    intro he
    have hh := length (piece_stop hp ht (by omega) H hx)
      (piece_stop hp ht (by omega) H' hy) (by omega) (by omega) he
    omega
  rintro x (h₁|h₁) y (h₂|h₂) he
  · exact marked_inj hp ht hk H h₁ h₂ he
  · exact (hn h₁ h₂ he).elim
  · exact (hn h₂ h₁ he.symm).elim
  · exact marked_inj hp ht (by omega) H' h₁ h₂ he

theorem regular_mark (hx : stops t k x) (hk : 0 < k) (hc : (lavaurs t)^[k] 0 ∈ basin) :
    x ∈ basin ∧ mark x ≠ 1 ∧ deriv mark x ≠ 0 := by
  have hb : x ∈ basin := hx.1 0 hk
  have he : mark x ≠ 1 := by
    intro h
    have hh : mark x = mark 0 := by rw [h,mark,coord_eq FlightTransport.origin,turn_jet.2.1]
    exact hx.2 ((same_flight hh t hk hx.1).1.mpr hc)
  have hd := HornRamification.incoming_free hb he
  have hu := (AbelSeam.turn_deriv _).comp x (incoming_analytic _ hb).differentiableAt.hasDerivAt
  refine ⟨hb,he,?_⟩
  change deriv (turn ∘ coord) x ≠ 0
  rw [hu.deriv]
  exact mul_ne_zero (mul_ne_zero kappa_size.2.2 (exp_ne_zero _)) hd

theorem analytic_mark : AnalyticOnNhd ℂ mark basin :=
  turn_jet.1.comp incoming_analytic (mapsTo_univ _ _)

theorem thickening (hC : IsCompact S) (hS : S ⊆ basin) (hi : InjOn mark S)
    (hd : ∀ w ∈ S, deriv mark w ≠ 0) :
    ∃ V, IsOpen V ∧ S ⊆ V ∧ V ⊆ basin ∧ InjOn mark V := by
  let T := {p : ℂ × ℂ | mark p.1 = mark p.2 → p.1 = p.2}
  have ht : S ×ˢ S ⊆ interior T := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_interior_iff_mem_nhds]
    by_cases he : x = y
    · subst y
      obtain ⟨U,hu,h⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
        (analytic_mark x (hS hx))).mpr (hd x hx)
      rw [nhds_prod_eq]
      exact mem_of_superset (prod_mem_prod hu hu) (fun _ hz => h hz.1 hz.2)
    · have h : mark x ≠ mark y := fun hh => he (hi hx hy hh)
      have ha := (analytic_mark x (hS hx)).continuousAt.comp
        (continuousAt_fst (p := (x,y)))
      have hb := (analytic_mark y (hS hy)).continuousAt.comp
        (continuousAt_snd (p := (x,y)))
      have hg := (ha.sub hb).eventually_ne (sub_ne_zero.mpr h)
      exact hg.mono (fun _ hn he' => (hn (sub_eq_zero.mpr he')).elim)
  obtain ⟨U,V,ho,ho',hs,hs',hh⟩ := generalized_tube_lemma hC hC isOpen_interior ht
  exact ⟨(U ∩ V) ∩ basin,(ho.inter ho').inter basin_open,subset_inter
    (subset_inter hs hs') hS,inter_subset_right,
    fun x hx y hy => show mark x = mark y → x = y from
      interior_subset (hh (show (x,y) ∈ U ×ˢ V from ⟨hx.1.1,hy.1.2⟩))⟩

end LeanLibrary.MarkedProjection
