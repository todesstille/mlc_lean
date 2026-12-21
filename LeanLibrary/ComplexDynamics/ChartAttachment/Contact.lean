module

public import LeanLibrary.ComplexDynamics.ChartAttachment.Landing

/-! ChartAttachment — Contact. -/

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

def initialSlice (F : ℂ → ℂ) (B : ℝ) :=
  (fun r : ℝ => E F (r:ℂ)) '' Icc 0 B

def finalSlice (G : ℂ → ℂ) (a : ℝ) :=
  (fun r : ℝ => G (r:ℂ)) '' Ici a

theorem initial_compact (he : Extension F x) (B : ℝ) : IsCompact (initialSlice F B) :=
  isCompact_Icc.image_of_continuousOn
    (he.regular.comp continuous_ofReal.continuousOn (fun _ hr => real_edge hr.1))

theorem final_closure (he : Extension G y) (ha : 0 < a) (hz : z ∈ closure (finalSlice G a)) :
    z = y ∨ z ∈ finalSlice G a := by
  by_cases hn : z = y
  · exact Or.inl hn
  right
  have hd := half_pos (dist_pos.mpr hn)
  obtain ⟨B,hB,h⟩ := he.far _ hd
  let D := (fun r : ℝ => G (r:ℂ)) '' Icc a B
  have hc : IsClosed D :=
    (isCompact_Icc.image_of_continuousOn
      ((he.regular.comp continuous_ofReal.continuousOn
        (show MapsTo (fun r : ℝ => (r:ℂ)) (Icc a B) edge from
          fun _ hr => real_edge (ha.le.trans hr.1))).congr (g := fun r : ℝ => G (r:ℂ))
        (fun _ hr => (he.same (real_half (ha.trans_le hr.1))).symm))).isClosed
  have hi : finalSlice G a ⊆ D ∪ closedBall y (dist z y/2) := by
    rintro _ ⟨r,hr,rfl⟩
    rcases le_or_gt r B with hh|hh
    · exact Or.inl ⟨r,⟨hr,hh⟩,rfl⟩
    have hu := h (r:ℂ) (real_edge (hB.trans hh).le)
      (by rwa [norm_real,Real.norm_eq_abs,abs_of_pos (hB.trans hh)])
    rw [he.same (real_half (hB.trans hh))] at hu
    exact Or.inr (mem_closedBall.mpr hu.le)
  rcases closure_minimal hi (hc.union isClosed_closedBall) hz with hh|hh
  · exact image_mono Icc_subset_Ici_self hh
  exact False.elim ((half_lt_self (dist_pos.mpr hn)).not_ge (mem_closedBall.mp hh))

theorem boundary_contact (H : Profile d u θ k t 0 F) (G' : Profile d u θ (k+1) t 0 G)
    (hF : Extension F x) (hi : MapsTo F half (escaping t k)) :
    (initialSlice F 1 ∩ closure (finalSlice G 1)).Nonempty := by
  obtain ⟨l,S,hl,hS⟩ := choose_interval H
  have hf := subprofile H hl
  have hg := subprofile G' hl
  obtain ⟨hf',hg'⟩ := ends_mem hf hg hS
  have ho : (1:ℂ) ∈ half := by simp [half]
  have hm : F 1 ∈ initialSlice F 1 :=
    ⟨1,⟨zero_le_one,le_rfl⟩,by simp [hF.same ho]⟩
  have hn : G 1 ∈ finalSlice G 1 := ⟨1,le_rfl,by simp⟩
  have hv : F 1 ∈ visible t k (k+1) (0+1) 1 :=
    ⟨k,⟨le_rfl,Nat.le_succ k⟩,hi ho,fun e => False.elim (Nat.succ_ne_self k e.symm),
      fun _ => by rw [H.final_value ho (hi ho).1]; simp⟩
  have hc := (between hf hg).closure hf.times hf.phases hS
    (Eventually.of_forall fun i => continuous_join (hf.unit i))
    (Eventually.of_forall fun i => along_join (hf.unit i)) (.inr ⟨_,hf',hv⟩)
  have he := (initial_compact hF 1).isClosed
  have hu : S ⊆ initialSlice F 1 ∪ closure (finalSlice G 1) := by
    apply hc.trans
    refine closure_minimal ?_ (he.union isClosed_closure)
    intro z hz
    rcases visible_slice hf hg hS hz with ⟨r,hr,hr',rfl⟩|⟨r,hr,rfl,_⟩
    · exact Or.inl ⟨r,⟨hr.le,hr'⟩,hF.same (real_half hr)⟩
    exact Or.inr (subset_closure ⟨r,hr,rfl⟩)
  obtain ⟨z,_,hz⟩ := isPreconnected_closed_iff.mp hS.connected _ _ he isClosed_closure hu
    ⟨_,hf',hm⟩ ⟨_,hg',subset_closure hn⟩
  exact ⟨z,hz⟩

end LeanLibrary.ChartAttachment
