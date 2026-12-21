module

public import LeanLibrary.ComplexDynamics.MirrorLine.Result
public import LeanLibrary.ComplexDynamics.InnerMultiplier.Result

/-! Locating the actual unit-angle satellite center in the bounded phase strip. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedCenter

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

def root (n : ℕ) := ((n:ℂ)+1)⁻¹
def entry (n : ℕ) : ℚ := ((n:ℚ)+1)⁻¹

theorem entry_cast (n : ℕ) : (entry n : ℂ) = root n := by simp [entry,root]

theorem entry_den (n : ℕ) : (entry n).den = n+1 := by
  unfold entry
  rw [← Nat.cast_add_one,Rat.den_inv,Rat.num_natCast,ite_eq_right (by omega)]
  exact Int.natAbs_natCast _

theorem entry_large (C : ℝ) : ∀ᶠ n : ℕ in atTop, Written C (entry n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)] with n hn
  refine ⟨(n:ℤ)+1,[],?_,?_⟩
  · intro j hj
    simp only [List.mem_singleton] at hj
    rw [hj]
    push_cast
    linarith [le_abs_self ((n:ℝ)+1)]
  simp [BlockFraction.ratio,entry]

theorem phase_cost (hc : 0 < C) (hn : 2*C < (n:ℝ)+1)
    (hu : ‖u-root n‖*((n:ℝ)+1)^2 ≤ C) :
    u ≠ 0 ∧ ‖(n:ℂ)-u⁻¹+1‖ ≤ 2*C := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have h₀ : (n:ℂ)+1 ≠ 0 := by exact_mod_cast hp.ne'
  have he : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by rw [← Nat.cast_add_one,Complex.norm_natCast];push_cast;rfl
  have hb : 1/2 ≤ ‖u‖*((n:ℝ)+1) := by
    have hh := norm_sub_norm_le (root n) u
    rw [norm_sub_rev,root,norm_inv,he] at hh
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_right hh hp.le
    rw [sub_mul,inv_mul_cancel₀ hp.ne'] at h₁
    unfold root at hu
    nlinarith [mul_lt_mul_of_pos_right (show 1/2 < ‖u-((n:ℂ)+1)⁻¹‖*((n:ℝ)+1)
      by linarith) hp]
  have hv : u ≠ 0 := by intro hl;rw [hl,norm_zero,zero_mul] at hb;linarith
  refine ⟨hv,?_⟩
  rw [show (n:ℂ)-u⁻¹+1 = (u-root n)*((n:ℂ)+1)/u by unfold root;field_simp;ring,
    norm_div,norm_mul,he,div_le_iff₀ (norm_pos_iff.mpr hv)]
  apply le_of_mul_le_mul_right _ hp
  nlinarith [mul_le_mul_of_nonneg_left hb hc.le]

theorem primary_charts (hr : r < 1) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop, ∃ D g,
      Step 1 (n+1) mainCardioid (entry n) (D,param (root n)) ∧
      Inside (n+1) D (root n) g ∧
      ∀ w ∈ patch r, g w ≠ 0 ∧ ‖(n:ℂ)-(g w)⁻¹+1‖ ≤ B := by
  obtain ⟨K,_,C,hC,h⟩ := primary_estimate hr
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [entry_large K,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*C))] with n hn hh hu
  obtain ⟨⟨D,c⟩,ht,_⟩ := rational_step Nat.one_pos
    (θ := entry n) (by rw [entry_den];omega) (cardioid_component fixed_locus)
  obtain ⟨g,he,hg,hl⟩ := h hn ht
  rw [entry_cast] at he
  rw [entry_den,← he] at ht
  simp only [entry_den,entry_cast,Nat.cast_succ] at hg hl
  exact ⟨D,g,ht,hg,fun w hw => phase_cost hC (by linarith) (hl w hw)⟩

end LeanLibrary.MarkedCenter
