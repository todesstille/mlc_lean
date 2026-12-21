module

public import LeanLibrary.ComplexDynamics.CenterRadius.Result

/-! Uniform separation for nearly critical returns above the height cutoff. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CenterSegment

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

open LeanLibrary.CenterRadius
variable {d : ℕ → ℕ} {γ : ℝ → ℂ}

theorem moving_picture (hd : Tendsto d (L : Filter ℕ) atTop)
    (hu : Tendsto U (L : Filter ℕ) (𝓝 z)) :
    Tendsto (fun k => picture (d k) (U k)) (L : Filter ℕ) (𝓝 (clock (L.map d) 0 z)) := by
  have hh : clock (L.map d) 0 z = profile L d z := by
    simp only [clock,Nat.cast_zero,sub_zero,Nat.sub_zero,profile,limUnder,Ultrafilter.coe_map,
      Filter.map_map,Function.comp_def]
  rw [hh]
  exact (profile_uniform hd).tendsto_comp (profile_entire hd).continuous.continuousAt hu

theorem compact_limit {S : Set ℂ} (hS : IsCompact S) (L : Ultrafilter ℕ) (h : ∀ i, U i ∈ S) :
    ∃ z ∈ S, Tendsto U (L : Filter ℕ) (𝓝 z) := by
  obtain ⟨z,hz,h₀⟩ := hS.ultrafilter_le_nhds (L.map U)
    (by rw [Ultrafilter.coe_map,le_principal_iff,mem_map];exact Eventually.of_forall h)
  rw [Ultrafilter.coe_map] at h₀
  exact ⟨_,hz,h₀⟩

/-- On any compact subset of the high domain, the inverse images
of small disks at the center value have uniformly small diameter. -/
theorem high_inverse {S : Set ℂ} (hS : IsCompact S)
    (hh : ∀ z ∈ S, 14/5 < z.im+Real.pi) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ n : ℕ in atTop, ∀ z ∈ S, ∀ w ∈ S,
      ‖picture n z-(-8/27)‖ < ρ → ‖picture n w-(-8/27)‖ < ρ → ‖z-w‖ < ε := by
  by_contra hb
  have hv (k : ℕ) : ∃ n ≥ k, ∃ z ∈ S, ∃ w ∈ S,
      ‖picture n z-(-8/27)‖ < 1/((k:ℝ)+1) ∧ ‖picture n w-(-8/27)‖ < 1/((k:ℝ)+1) ∧
        ε ≤ ‖z-w‖ := by
    by_contra! h
    exact hb ⟨1/((k:ℝ)+1),by positivity,eventually_atTop.mpr ⟨k,h⟩⟩
  choose d hd U hu V hv h₁ h₂ h₃ using hv
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hD : Tendsto d (L : Filter ℕ) atTop :=
    (tendsto_atTop_mono hd tendsto_id).mono_left hl
  obtain ⟨z,hz,ht⟩ := compact_limit hS L hu
  obtain ⟨w,hw,hs⟩ := compact_limit hS L hv
  have he {U : ℕ → ℂ} {z : ℂ} (h : Tendsto U (L : Filter ℕ) (𝓝 z))
      (hb : ∀ k, ‖picture (d k) (U k)-(-8/27)‖ < 1/((k:ℝ)+1)) :
      clock (L.map d) 0 z = -8/27 := by
    apply tendsto_nhds_unique (moving_picture hD h)
    apply Tendsto.mono_left _ hl
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hb k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hzw := unique_phase (L := L.map d) (by rw [Ultrafilter.coe_map];exact hD)
    (he ht h₁) (he hs h₂) (hh z hz) (hh w hw)
  have hc := ge_of_tendsto (ht.sub hs).norm (Eventually.of_forall h₃)
  rw [hzw,sub_self,norm_zero] at hc
  exact hε.not_ge hc

end LeanLibrary.CenterSegment
