module

public import LeanLibrary.ComplexDynamics.PhaseWindow.Transfer

/-! PhaseWindow — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseWindow

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

theorem transfers (hk : IsCompact K) (hi : K ⊆ X) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∃ g, Transfer K n m g := by
  filter_upwards [prepare hk hi, tendsto_natCast_atTop_atTop.eventually QuadraticShot.windows]
    with n hn hw
  obtain ⟨r,h⟩ := hn
  filter_upwards [hw.2,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop r⁻¹)] with m hm hl
  exact (show Control K n m r from ⟨h,hm,hl⟩).transfer

theorem shift (m n : ℕ) (t : ℂ) : angle (n+m) (t+n) = angle m t := by
  simp only [angle,Nat.cast_add];congr 1;ring

/-- An inverse of the actual critical orbit at logarithmic parameter
1/(N−z). The bound on z depends on the compact set only. No limit of
a chosen subsequence or of a family of Fatou coordinates is used. -/
theorem inverse_phase (hk : IsCompact K) (hi : K ⊆ X) :
    ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∃ P : ℂ → ℂ,
      ContinuousOn P K ∧ AnalyticOnNhd ℂ P (interior K) ∧ InjOn P K ∧
        ∀ u ∈ K, ‖P u‖ ≤ B ∧ orbit Qzero (angle N (P u)) N = u^2 := by
  obtain ⟨n,h,hpos⟩ := ((transfers hk hi).and (eventually_gt_atTop 0)).exists
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  refine ⟨(n:ℝ)/8,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (n+m)] with N hN
  obtain ⟨g,hg⟩ := hm (N-n) (by omega)
  rw [show N = n+(N-n) by omega]
  refine ⟨fun u => g u+n,hg.continuous.add continuousOn_const,
    fun u hu => (hg.analytic u hu).fun_add analyticAt_const,
    fun _ hx _ hy he => hg.injective hx hy (add_right_cancel he),?_⟩
  intro u hu
  simp only [shift,hg.arrives u hu,and_true]
  simpa only [dist_eq_norm,sub_neg_eq_add] using hg.close u hu

end LeanLibrary.PhaseWindow
