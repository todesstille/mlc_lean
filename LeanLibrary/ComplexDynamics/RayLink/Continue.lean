module

public import LeanLibrary.ComplexDynamics.DyadicTrace.Result

/-! An exterior continuum connecting the dyadic tip to the real ray. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayLink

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

open LeanLibrary.RayWindow

open LeanLibrary.DyadicTrace
variable {Q : ℂ → ℂ}

/-- Uniqueness by continuation from any common choice of the center.
The competing branch need only be continuous on the target arc. -/
theorem continued (hi : targets ⊆ interior K) (hp : Sheet n B K P)
    (hc : ContinuousOn Q targets) (he : ∀ z ∈ targets, picture n (Q z) = z^2)
    (ht : P (axis centerMark) = Q (axis centerMark)) : EqOn P Q targets := by
  let R (x y : ℂ) := (P x = Q x ↔ P y = Q y)
  have hl (x) (hx : x ∈ targets) : ∀ᶠ y in 𝓝[targets] x, R x y := by
    by_cases h : P x = Q x
    · have hnx := (targets_mem hx).1
      have hh := hp.regular _ (hi hx)
      have hk := mem_interior_iff_mem_nhds.mp (hi hx)
      have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hh).mp ⟨K,hk,hp.injective⟩
      have ho : P '' (K ∩ ball x ‖x‖) ∈ 𝓝 (Q x) := by
        rw [← h,← hh.hasStrictDerivAt.map_nhds_eq hd]
        exact image_mem_map (inter_mem hk (ball_mem_nhds _ (norm_pos_iff.mpr hnx)))
      filter_upwards [self_mem_nhdsWithin,(hc x hx).preimage_mem_nhdsWithin ho,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (norm_pos_iff.mpr hnx))] with y hy hm hv
      obtain ⟨w,⟨hw,hw'⟩,hw''⟩ := hm
      have hyw : w^2 = y^2 := by rw [← hp.hits _ hw,hw'',he _ hy]
      have h' : w = y := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hyw with h'|h'
        · exact h'
        subst w
        have h₁ := mem_ball.mp hw'
        have h₂ := mem_ball.mp hv
        rw [← dist_neg_neg (a := -y) (b := x),neg_neg] at h₁
        have ht := dist_triangle x y (-x)
        rw [dist_eq_norm x (-x),sub_neg_eq_add,← two_mul,norm_mul,norm_ofNat,dist_comm x y] at ht
        linarith
      exact iff_of_true h (h' ▸ hw'')
    · have ha := hp.continuous.mono (hi.trans interior_subset)
      filter_upwards [((ha x hx).tendsto.sub (hc x hx).tendsto).eventually_ne
        (sub_ne_zero.mpr h)] with y hy
      exact iff_of_false h (sub_ne_zero.mp hy)
  intro z hz
  have hm : axis centerMark ∈ targets := Or.inl (Or.inl (mem_image_of_mem axis marked.1))
  have hr := OuterBridge.connected.isPreconnected.induction₂ R hl
    (fun _ _ _ _ _ _ h₁ h₂ => Iff.trans h₁ h₂) (fun _ _ _ _ h => Iff.symm h) hm hz
  exact hr.mp ht

end LeanLibrary.RayLink
