module

public import LeanLibrary.ComplexDynamics.SuccessiveCharts.Window

/-! SuccessiveCharts — Witness. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SuccessiveCharts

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

def secure (F : ℂ → ℂ) : Prop :=
  ∃ D, IsCompact D ∧ D ⊆ basin ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → F r ∈ D

theorem ends_mem (H : Profile d u θ k t 0 F) (G' : Profile d u θ (k+1) t h G)
    (hS : Limit (join d u θ k) S) : F 1 ∈ S ∧ G 1 ∈ S := by
  have he : (1:ℂ) ∈ half := by simp [half]
  exact ⟨sample_mem hS.outer tendsto_id (t := fun _ => 1)
      ((H.point he).congr fun n => (ends _ _ _ _ n).2.symm),
    sample_mem hS.outer tendsto_id (t := fun _ => 0)
      ((G'.point he).congr fun n => (ends _ _ _ _ n).1.symm)⟩

theorem visible_slice (H : Profile d u θ k t 0 F) (G' : Profile d u θ (k+1) t h G)
    (hS : Limit (join d u θ k) S)
    (hx : x ∈ S ∩ visible t k (k+1) (h+1) 1) :
    (∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ F r = x) ∨ (∃ r : ℝ, 1 ≤ r ∧ G r = x ∧ x ∈ basin) := by
  obtain ⟨s,hv⟩ := hS.attain x hx.1
  obtain ⟨j,⟨hj,hj'⟩,he,hb,ha⟩ := hx.2
  have hm := (marked_join (d := d) (u := u) (k := k) H.unit).mono fun n hn => hn (s n)
  rcases (show j = k ∨ j = k+1 by omega) with rfl|rfl
  · left
    refine ⟨_,he.2,ha rfl,?_⟩
    simpa only [sub_zero] using H.place hv he.1 he.2 hm
  · right
    have hh := hb rfl
    exact ⟨value t (k+1) x-h,by linarith,G'.place hv he.1 (by linarith) hm,
      he.1 0 (Nat.succ_pos _)⟩

theorem witness (H : Profile d u θ k t 0 F) (G' : Profile d u θ (k+1) t h G)
    (hs : secure F) : ∃ w ∈ half, G w ∈ basin := by
  obtain ⟨l,S,hl,hS⟩ := choose_interval H
  have hf := subprofile H hl
  have hg := subprofile G' hl
  obtain ⟨hf',hg'⟩ := ends_mem hf hg hS
  have ho : (1:ℂ) ∈ half := by simp [half]
  obtain ⟨D,hd,hi,hb⟩ := hs
  have hm : F 1 ∈ D := by simpa using hb 1 zero_lt_one le_rfl
  by_contra! hnone
  have hn : F 1 ≠ G 1 := by
    intro he
    exact hnone 1 ho (he ▸ hi hm)
  have hc := (between hf hg).closure hf.times hf.phases hS
    (Eventually.of_forall fun i => continuous_join (hf.unit i))
    (Eventually.of_forall fun i => along_join (hf.unit i)) (.inl ⟨_,hf',_,hg',hn⟩)
  have hsub : S ∩ visible t k (k+1) (h+1) 1 ⊆ D := by
    intro x hx
    rcases visible_slice hf hg hS hx with ⟨r,hr,hr',rfl⟩|⟨r,hr,rfl,hm⟩
    · exact hb _ hr hr'
    exact False.elim (hnone _ (show (r:ℂ) ∈ half by
      change 0 < (r:ℂ).re; rw [ofReal_re];linarith) hm)
  exact hnone 1 ho (hi (closure_minimal hsub hd.isClosed (hc hg')))

theorem inside (H : Profile d u θ k t 0 F) (G' : Profile d u θ (k+1) t h G)
    (hs : secure F) : MapsTo G half basin := by
  obtain ⟨w,hw,hg⟩ := witness H G' hs
  have hi : MapsTo G half K :=
    fun z hz => G'.before hz (Nat.succ_pos k) (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
  rcases G'.analytic.is_constant_or_isOpen half_convex.isPreconnected with ⟨b,hb⟩|ho
  · intro z hz
    rw [(hb z hz).trans (hb w hw).symm]; exact hg
  have ho' := ho half (Subset.refl _) half_open
  intro z hz
  rw [← interior_basin]
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (ho'.mem_nhds (mem_image_of_mem G hz)) hi.image_subset)

end LeanLibrary.SuccessiveCharts
