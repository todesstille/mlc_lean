module

public import LeanLibrary.ComplexDynamics.HeightBarrier.Branches

/-! HeightBarrier — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HeightBarrier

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

theorem unique_phase (hl : (L : Filter ℕ) ≤ atTop)
    (hx : clock L 0 x = -8/27) (hy : clock L 0 y = -8/27)
    (h₁ : 14/5 < x.im+Real.pi) (h₂ : 14/5 < y.im+Real.pi) : x = y := by
  have hn : clock L 0 x ≠ 0 := by rw [hx];norm_num
  have hm : clock L 0 y ≠ 0 := by rw [hy];norm_num
  have he (n : ℕ) : raw L (n+1) x = raw L (n+1) y := by
    induction n with
    | zero => rw [first_branch hl hx h₁,first_branch hl hy h₂]
    | succ n ih =>
      apply inverse_unique (prescribed hl hx h₁ n).2 (prescribed hl hy h₂ n).2
      rwa [← (finite hl hn (n+1)).2.2,← (finite hl hm (n+1)).2.2]
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((difference hl x y).comp (tendsto_add_atTop_nat 1))
  apply tendsto_const_nhds.congr
  intro n
  simp only [comp_apply,he,sub_self]

theorem margin (hz : ‖z+1‖ ≤ 1/Real.pi) : 14/5 < z.im+Real.pi := by
  have hh := (abs_im_le_norm (z+1)).trans hz
  rw [add_im,one_im,add_zero] at hh
  have he := (abs_le.mp hh).1
  have hu : 1/Real.pi < 1/3 := by rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)];linarith [Real.pi_gt_three]
  linarith [Real.pi_gt_d2]

/-- Every limit has precisely one solution of the center equation
above the explicit height cutoff. It is the limit of marked centers. -/
theorem limit_center (hl : (L : Filter ℕ) ≤ atTop) :
    ∃ z, ‖z+1‖ ≤ 1/Real.pi ∧ clock L 0 z = -8/27 ∧
    14/5 < z.im+Real.pi ∧
    ∀ w : ℂ, clock L 0 w = -8/27 → 14/5 < w.im+Real.pi → w = z := by
  obtain ⟨B,hB,_,_,h⟩ := marked_center le_rfl zero_lt_one
  choose! D g hg using (eventually_atTop.mp h).choose_spec
  let U n := phase n (g n) 0
  have ht : ∀ᶠ n in (L : Filter ℕ), ‖U n+1‖ ≤ 1/Real.pi ∧ picture n (U n) = -8/27 := by
    apply Eventually.filter_mono hl
    filter_upwards [eventually_ge_atTop (eventually_atTop.mp h).choose,eventually_gt_atTop 0]
      with n hn hm
    exact ⟨center_phase hm (hg n hn).attachment (hg n hn).inside,(hg n hn).center⟩
  obtain ⟨z,hz,h₀⟩ := (isCompact_closedBall (-1:ℂ) (1/Real.pi)).ultrafilter_le_nhds (L.map U)
    (by rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
        exact ht.mono fun n hn => mem_closedBall.mpr (by rw [dist_eq_norm,sub_neg_eq_add];exact hn.1))
  have hu : Tendsto U (L : Filter ℕ) (𝓝 z) := by rw [Ultrafilter.coe_map] at h₀;exact h₀
  have he : clock L 0 z = -8/27 := by
    apply tendsto_nhds_unique ((clock_convergence hl).tendsto_comp
      (clock_entire hl 0).continuous.continuousAt hu)
    exact tendsto_const_nhds.congr' (ht.mono fun _ hh => hh.2.symm)
  rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add] at hz
  exact ⟨z,hz,he,margin hz,fun _ hw hh => unique_phase hl hw he hh (margin hz)⟩

end LeanLibrary.HeightBarrier
