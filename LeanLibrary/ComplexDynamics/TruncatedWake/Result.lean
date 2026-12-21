module

public import LeanLibrary.ComplexDynamics.TruncatedWake.Witness

/-! TruncatedWake — Result. -/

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

theorem last_crossing {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (ht : t ∈ Ioc (0:ℝ) H) (h₁ : B < f t) (h₂ : f H < B) :
    ∃ s ∈ Ioc (0:ℝ) H, f s = B ∧ ∀ u ∈ Ioc s H, f u < B := by
  have h := hf.mono (show Icc t H ⊆ Ioi 0 from fun z hz => ht.1.trans_le hz.1)
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' ht.2 h (show B ∈ Icc (f H) (f t) from
    ⟨h₂.le,h₁.le⟩)
  obtain ⟨s,⟨hs,he⟩,hm⟩ := (isCompact_Icc.of_isClosed_subset
    (h.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := B)))
    inter_subset_left).exists_isMaxOn ⟨z,hz,hz'⟩ continuousOn_id
  refine ⟨s,⟨ht.1.trans_le hs.1,hs.2⟩,he,?_⟩
  intro u hu
  by_contra! hne
  have hus : t ≤ u := hs.1.trans hu.1.le
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' hu.2 (h.mono (Icc_subset_Icc hus le_rfl))
    (show B ∈ Icc (f H) (f u) from ⟨h₂.le,hne⟩)
  exact (hu.1.trans_le hv.1).not_ge (hm (a := v) ⟨⟨hus.trans hv.1,hv.2⟩,hv'⟩)

/-- An oversized limb forces a first exit (traversed inward from the cap)
on one of its exact characteristic rays. At the exit the rescaled radius is
exactly L and the full ray segment outward to the cap has smaller radius. -/
theorem first_exit {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0:ℝ), ∀ᶠ q : ℕ in atTop, ∀ L > B,
    ∀ c ∈ closedWake (firstAngle q) (2*firstAngle q) (plane q 0),
      L < (q:ℝ)^3 * dist c (plane q 0) →
      ∃ y ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∃ s ∈ Ioc (0:ℝ) (height q),
        s < ε/4^q ∧ (q:ℝ)^3 * dist (parameterRay (direction y) s) (plane q 0) = L ∧
        ∀ u ∈ Ioc s (height q),
          (q:ℝ)^3 * dist (parameterRay (direction y) u) (plane q 0) < L := by
  obtain ⟨B,hB,hb⟩ := witness hε
  obtain ⟨K,hK,hk⟩ := edges hε 0
  refine ⟨max B K,lt_max_of_lt_left hB,?_⟩
  filter_upwards [hb,hk] with q hb' hk'
  intro L hL c hc hl
  obtain ⟨y,hy,t,ht,_,ht',hh⟩ := hb' L ((le_max_left _ _).trans_lt hL) c hc hl
  obtain ⟨s,hs,he,hu⟩ := last_crossing
    (f := fun u => (q:ℝ)^3 * dist (parameterRay (direction y) u) (plane q 0))
    (continuousOn_const.mul (continuous_dist.comp_continuousOn
      ((parameter_ray_continuous (direction_norm y)).prodMk continuousOn_const)))
    ht ht' hh
  refine ⟨y,hy,s,hs,?_,he,hu⟩
  by_contra! hm
  refine (not_le_of_gt ((le_max_right _ _).trans_lt hL)) (he ▸ hk' s hm hs.2 y ?_)
  simp only [mem_insert_iff,mem_singleton_iff] at hy
  simp [hy,sub_eq_zero]

end LeanLibrary.TruncatedWake
