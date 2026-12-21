module

public import LeanLibrary.ComplexDynamics.TruncatedWake.Maximum

/-! TruncatedWake — Witness. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TruncatedWake

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays
open LeanLibrary.MandelbrotUniformization LeanLibrary.CriticalCoordinate
open LeanLibrary.HyperbolicComponents
open LeanLibrary.DiskRadical LeanLibrary.InnerMultiplier
open LeanLibrary.DyadicOrientation LeanLibrary.ExteriorCone LeanLibrary.RayWindow
open LeanLibrary.UnitFractionOrbit LeanLibrary.LeftRay LeanLibrary.MeridianArc
open LeanLibrary.CriticalShot LeanLibrary.CompanionTip
open LeanLibrary.OuterBridge LeanLibrary.QuadraticShot
variable {n q : ℕ} {a s t δ x y B C : ℝ} {c : ℂ}

open LeanLibrary.PeriodicEdges
open LeanLibrary.MarkedWake LeanLibrary.ClosedWake LeanLibrary.TwoWakeSides
open LeanLibrary.PairComplement LeanLibrary.WakeBoundary LeanLibrary.ClosedParameters
open LeanLibrary.GapParameters LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.MandelbrotConnected LeanLibrary.ParameterLevels
variable {b H : ℝ} {r : ℂ}

theorem primary (hq : 1 < q) :
    WakeData (firstAngle q) (2*firstAngle q) (q-1) (plane q 0) := by
  cases q with
  | zero => omega
  | succ n =>
    have he : plane (n+1) 0 = LeanLibrary.CardioidPortrait.cardioidParam
        (primaryMultiplier (n+1)) := by
      simp only [plane,angle,sub_zero,LiftedFamily.param,primaryMultiplier,
        LiftedPortrait.internalRotation,one_div,ofReal_inv,ofReal_natCast,LogarithmicRotation.turn,LogarithmicRotation.kappa]
      congr 2
      exact mul_comm _ _
    rw [he]
    exact CompanionWake.data hq

/-- At every large enough scale crossed by a closed limb, a characteristic
edge goes strictly beyond that scale at a very small positive potential. -/
theorem witness {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0:ℝ), ∀ᶠ q : ℕ in atTop, ∀ L > B,
    ∀ c ∈ closedWake (firstAngle q) (2*firstAngle q) (plane q 0),
      L < (q:ℝ)^3 * dist c (plane q 0) →
      ∃ y ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∃ t ∈ Ioc (0:ℝ) (height q),
        t < ε/4^q ∧ L < (q:ℝ)^3 * dist (parameterRay (direction y) t) (plane q 0) ∧
        (q:ℝ)^3 * dist (parameterRay (direction y) (height q)) (plane q 0) < L := by
  obtain ⟨B,hB,hb⟩ := cross_section (Real.log_pos (by norm_num : (1:ℝ) < 16))
  obtain ⟨K,hK,hk⟩ := edges hε 0
  refine ⟨max B K,lt_max_of_lt_left hB,?_⟩
  filter_upwards [hb,hk,eventually_gt_atTop 1] with q hb' hk' hq
  intro L hL c hc hl
  have hp : (0:ℝ) < (q:ℝ)^3 := by positivity
  have ht := hb' (height q) le_rfl le_rfl
  have ha : firstAngle q < 2 * firstAngle q := by
    obtain ⟨_,_,_,hg,_⟩ := (primary hq).witness
    exact hg.lower
  by_contra hf
  refine (not_le_of_gt ((div_lt_iff₀' hp).mpr hl))
    (trap (primary hq) (height_pos q) (plane q 0) ?_ ?_ ?_ hc)
  · rw [dist_self]
    exact div_nonneg (((lt_max_of_lt_left hB).trans hL).le) hp.le
  · intro y hy t ht'
    rw [le_div_iff₀' hp]
    by_contra! h
    have hu : y ∈ Icc (firstAngle q) (2*firstAngle q) := by
      rcases hy with rfl|hy
      · exact left_mem_Icc.mpr ha.le
      rw [mem_singleton_iff.mp hy]
      exact right_mem_Icc.mpr ha.le
    refine hf ⟨y,hy,t,ht',?_,h,(ht y hu).trans_lt ((le_max_left _ _).trans_lt hL)⟩
    by_contra! he
    apply (not_le_of_gt h)
    refine (hk' t he ht'.2 y ?_).trans ((le_max_right _ _).trans hL.le)
    simp only [mem_insert_iff,mem_singleton_iff] at hy
    simp [hy,sub_eq_zero]
  · intro y hy
    exact (le_div_iff₀' hp).mpr ((ht y (Ioo_subset_Icc_self hy)).trans
      ((le_max_left _ _).trans hL.le))

end LeanLibrary.TruncatedWake
