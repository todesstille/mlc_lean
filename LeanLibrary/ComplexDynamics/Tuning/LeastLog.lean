module

public import LeanLibrary.ComplexDynamics.Tuning.SatelliteMarks

/-! Least logarithmic size and its maximum over a finite satellite copy. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.TrappedReturn LeanLibrary.SatelliteNesting
open LeanLibrary.MarkedStraightening LeanLibrary.MilnorGeometry LeanLibrary.SatelliteTower
open LeanLibrary.CharacteristicGap LeanLibrary.ClosedWake LeanLibrary.ReturnLocus
open LeanLibrary.RationalLanding LeanLibrary.ExternalUniformization LeanLibrary.MilnorUniformization
open LeanLibrary.HyperbolicComponents LeanLibrary.InfiniteSatelliteMarks
open LeanLibrary.TowerCriticalVisits LeanLibrary.ParabolicRoots LeanLibrary.PeriodicParameterPair
open LeanLibrary.ParameterRays LeanLibrary.ParabolicAccessPeriod LeanLibrary.CommonParameterTip
open LeanLibrary.FourRayReturn LeanLibrary.WakeBoundary LeanLibrary.WakePeriods
open CriticalRay

variable {α β : ℝ} {a b c d t x y z u v w : ℂ} {m n : ℕ}
  {U D V J : Set ℂ} {A : ℂ → ℂ} {G H : ℂ ≃ₜ ℂ}
open LeanLibrary.RayPersistence LeanLibrary.FullPrimaryPortrait LeanLibrary.PhaseCoincidence
open LeanLibrary.MovingRayTurn LeanLibrary.ClosedRay
variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i j k : ℕ} {S : ∀ i, LevelSector p B θ roots i}
open LeanLibrary.RationalAttachments

/-- For a nonzero multiplier this is the minimum over all logarithms.
The chosen value at zero is irrelevant. -/
def logSize (z : ℂ) : ℝ := ‖Complex.log z‖

theorem log_in_strip (hz : ‖z‖ < Real.pi) : Complex.log (Complex.exp z) = z := by
  have hh := abs_lt.mp ((abs_im_le_norm z).trans_lt hz)
  exact Complex.log_exp hh.1 hh.2.le

theorem least_log (hz : z ≠ 0) : IsLeast {r : ℝ | ∃ L : ℂ, Complex.exp L = z ∧ ‖L‖ = r}
    (logSize z) := by
  refine ⟨⟨Complex.log z,Complex.exp_log hz,rfl⟩,?_⟩
  rintro _ ⟨L,rfl,rfl⟩
  unfold logSize
  by_cases h : |L.im| < Real.pi
  · rw [Complex.log_exp (abs_lt.mp h).1 (abs_lt.mp h).2.le]
  have hi := (abs_arg_le_pi (Complex.exp L)).trans (le_of_not_gt h)
  have he : (Complex.log (Complex.exp L)).re = L.re := by
    rw [log_re,norm_exp,Real.log_exp]
  have hn := sq_le_sq.mpr hi
  rw [← log_im] at hn
  have he' := sq_norm_sub_sq_re (Complex.log (Complex.exp L))
  rw [he] at he'
  nlinarith [sq_norm_sub_sq_re L,norm_nonneg L]

private theorem log_size_formula (hz : z ≠ 0) : logSize z =
    Real.sqrt ((Real.log ‖z‖)^2 + (Real.arccos (z.re / ‖z‖))^2) := by
  have h : Real.arccos (z.re / ‖z‖) = |z.arg| :=
    Real.arccos_eq_of_eq_cos (abs_nonneg _) (abs_arg_le_pi _)
      (by rw [Real.cos_abs,cos_arg hz])
  rw [h,sq_abs,← log_im,← log_re,← sq_norm_sub_sq_re,add_sub_cancel,
    Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- Continuity of the minimum also holds on the negative real axis. -/
theorem logSize_continuous (hz : z ≠ 0) : ContinuousAt logSize z := by
  have hn := norm_ne_zero_iff.mpr hz
  have hf := ((continuous_norm.continuousAt.log hn).pow 2).add
    ((Real.continuous_arccos.continuousAt.comp
      (continuous_re.continuousAt.div continuous_norm.continuousAt hn)).pow 2)
  exact hf.sqrt.congr (eventually_ne_nhds hz |>.mono fun _ h => (log_size_formula h).symm)

theorem mark_nonzero (h : SatelliteChain p B θ roots)
    (hc : c ∈ levelLocus S n) (hj : j ≤ n) : levelMultiplier S j c ≠ 0 := by
  rcases (finite_mark h hc hj).2.2.2.2 with hm | ⟨_,_,he⟩
  · exact norm_pos_iff.mp (zero_lt_one.trans hm)
  · rw [he]
    exact (angle_order (θ j)).ne_zero (θ j).den_ne_zero

/-- The plane of the chain is arbitrary. Apply to a shifted chain for
a different starting plane. Indices in Lean start at zero for attachments. -/
def markRadius (S : ∀ i, LevelSector p B θ roots i) (j n : ℕ) : ℝ :=
  sSup ((logSize ∘ levelMultiplier S j) '' levelLocus S n)

theorem mark_maximum (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (hj : j ≤ n) :
    IsGreatest ((logSize ∘ levelMultiplier S j) '' levelLocus S n) (markRadius S j n) := by
  have hf : ContinuousOn (logSize ∘ levelMultiplier S j) (levelLocus S n) := by
    intro x hx
    exact ((logSize_continuous (mark_nonzero h hx hj)).comp
      (finite_mark h hx hj).2.1.continuousAt).continuousWithinAt
  have hs := return_locus_compact (S n).data.wake
  obtain ⟨x,hx,hm⟩ := hs.1.exists_isMaxOn ⟨_,hs.2.2⟩ hf
  have hg : IsGreatest ((logSize ∘ levelMultiplier S j) '' levelLocus S n)
      (logSize (levelMultiplier S j x)) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  rw [markRadius,hg.csSup_eq]
  exact hg

theorem mark_radius_decreases (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (hj : j ≤ n) (hn : n ≤ k) :
    markRadius S j k ≤ markRadius S j n :=
  (mark_maximum h S (hj.trans hn)).mono (mark_maximum h S hj)
    (image_mono (level_nesting h S hn))

/-- The entire disk of radius π is available for the small branch.
All the local germs are restrictions of one analytic function near
the compact set. No connectedness assumption is used in gluing. -/
theorem small_mark_log (h : SatelliteChain p B θ roots) (hj : j ≤ n)
    (hr : markRadius S j n < Real.pi) :
    AnalyticOnNhd ℂ (Complex.log ∘ levelMultiplier S j) (levelLocus S n) ∧
    ∀ c ∈ levelLocus S n,
      ‖Complex.log (levelMultiplier S j c)‖ ≤ markRadius S j n ∧
      ∃! L : ℂ, Complex.exp L = levelMultiplier S j c ∧ ‖L‖ < Real.pi := by
  have hb (x : ℂ) (hx : x ∈ levelLocus S n) :
      ‖Complex.log (levelMultiplier S j x)‖ ≤ markRadius S j n :=
    (mark_maximum h S hj).2 (mem_image_of_mem _ hx)
  constructor
  · intro x hx
    have hh := (abs_im_le_norm _).trans_lt ((hb x hx).trans_lt hr)
    rw [log_im] at hh
    exact (finite_mark h hx hj).2.1.clog (mem_slitPlane_iff_arg.mpr
      ⟨(abs_lt.mp hh).2.ne,mark_nonzero h hx hj⟩)
  · intro x hx
    refine ⟨hb x hx,Complex.log _,⟨Complex.exp_log (mark_nonzero h hx hj),
      (hb x hx).trans_lt hr⟩,?_⟩
    rintro L ⟨he,hL⟩
    rw [← he,log_in_strip hL]

end LeanLibrary.Tuning
