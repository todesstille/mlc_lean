module

public import LeanLibrary.ComplexDynamics.RayWindow.Transfer

/-! RayWindow — Connected. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayWindow

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

open LeanLibrary.CenterContact
variable {d D₀ Y : ℝ}

open LeanLibrary.HeightBarrier LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge
open LeanLibrary.SheetEscape LeanLibrary.TransitArcs LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets

open LeanLibrary.CenterHistory
variable {P : ℂ → ℂ} {V : Set ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.OuterBridge LeanLibrary.CenterRadius
variable {K : Set ℂ}

open LeanLibrary.CompanionTip LeanLibrary.ArmExterior LeanLibrary.CanonicalRays
open LeanLibrary.CanonicalFixedMarks LeanLibrary.RayPersistence LeanLibrary.ZeroRayLanding
open LeanLibrary.DynamicalRays

open LeanLibrary.Tuning.CriticalRay LeanLibrary.ClosedRay LeanLibrary.ExternalEscape
open LeanLibrary.MovingRayTurn LeanLibrary.ParameterRays LeanLibrary.ChildRayPortrait

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalPotential
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants LeanLibrary.HighContraction LeanLibrary.HighSeriesLimit
open LeanLibrary.ExteriorStability LeanLibrary.ScaledIteration LeanLibrary.HighInjectivity
open LeanLibrary.RayQuadrant LeanLibrary.HighRayLevels
variable {c : ℂ} {H₀ : ℕ → ℂ → ℂ} {σ : ℝ}

open LeanLibrary.LeftRay LeanLibrary.SignedTip

def Trace (n : ℕ) (u c : ℂ) := insert c (parameterRay u '' Ioc 0 (LeftRay.height n))

theorem trace_connected (n : ℕ) (hu : ‖u‖ = 1) (hl : ParameterLands u c) :
    IsPreconnected (Trace n u c) := by
  have hh : IsPreconnected (parameterRay u '' Ioc 0 (LeftRay.height n)) :=
    isPreconnected_Ioc.image _ ((parameter_ray_continuous hu).mono (fun _ hx => hx.1))
  have hc : c ∈ closure (parameterRay u '' Ioc 0 (LeftRay.height n)) := by
    apply mem_closure_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds (LeftRay.height_pos n))] with x hx hx'
    exact mem_image_of_mem _ ⟨hx,hx'⟩
  exact hh.subset_closure (subset_insert ..) (insert_subset hc subset_closure)

theorem covered {H : ℂ → ℂ} {S : Set ℂ} (hk : IsCompact K)
    (hj : InjOn H K) (hc : ContinuousOn H K) (ha : AnalyticOnNhd ℂ H (interior K))
    (hs : IsPreconnected S) (hi : (S ∩ H '' K).Nonempty)
    (hh : ∀ u ∈ K, H u ∈ S → u ∈ core) (hw : core ⊆ interior K) : S ⊆ H '' core := by
  let V := H '' K
  have ho : IsOpen Vᶜ := (hk.image_of_continuousOn hc).isClosed.isOpen_compl
  have hu {z} (hz : z ∈ S) (hv : z ∈ V) : z ∈ interior V := by
    obtain ⟨w,hw',rfl⟩ := hv
    have hl := hw (hh w hw' hz)
    have hm := mem_interior_iff_mem_nhds.mp hl
    have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (ha _ hl)).mp ⟨K,hm,hj⟩
    rw [mem_interior_iff_mem_nhds,← (ha _ hl).hasStrictDerivAt.map_nhds_eq hd]
    exact Filter.mem_map.mpr (Filter.mem_of_superset hm (subset_preimage_image _ _))
  obtain ⟨x,hx,hx'⟩ := hi
  have hsub : S ⊆ interior V := hs.subset_left_of_subset_union isOpen_interior ho
    (disjoint_compl_right.mono_left interior_subset)
    (fun z hz => or_iff_not_imp_right.mpr fun h => hu hz (not_not.mp h)) ⟨x,hx,hu hx hx'⟩
  intro z hz
  obtain ⟨w,hw',rfl⟩ := (show z ∈ H '' K from interior_subset (hsub hz))
  exact ⟨w,hh w hw' hz,rfl⟩

end LeanLibrary.RayWindow
