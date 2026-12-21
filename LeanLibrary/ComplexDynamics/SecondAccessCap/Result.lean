module

public import LeanLibrary.ComplexDynamics.SecondAccessCap.Section

/-! SecondAccessCap — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondAccessCap

open Function Set Filter Metric Topology Complex
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.OuterBridge
open LeanLibrary.DynamicalRays LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.PeriodicDirections
variable {P Q : Root} {j b : Bool} {i k l m q : ℕ} {u : ℂ} {s t : ℝ}
open LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open scoped ComplexConjugate
open LeanLibrary.ParameterRays LeanLibrary.MandelbrotUniformization LeanLibrary.BottcherWindow
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate

open LeanLibrary.TunedRayProximity
open LeanLibrary.ParameterRays LeanLibrary.PeriodicEdges LeanLibrary.ClosedWake
open LeanLibrary.RayPhaseWindow LeanLibrary.HyperbolicComponents
variable {a d b₀ B H : ℝ} {w c : ℂ} {n : ℕ}

open LeanLibrary.TruncatedWake

/-- A priori control at the vertex is unnecessary. The same ray
witness exists even if the vertex itself lies outside the disc. -/
theorem ray_witness {r : ℂ} (hw : WakeData a d n r) (ht : 0 < H) (hB : 0 ≤ B)
    (hh : ∀ y ∈ Ioo a d, dist (parameterRay (direction y) H) w ≤ B)
    (hd : 2*B < diam (closedWake a d r)) :
    ∃ y ∈ ({a,d} : Set ℝ), ∃ t ∈ Ioc 0 H, B < dist (parameterRay (direction y) t) w := by
  by_contra! h
  have hr : dist r w ≤ B := by
    refine le_of_tendsto (hw.left.dist (tendsto_const_nhds (x := w))) ?_
    filter_upwards [Ioc_mem_nhdsGT ht] with t ht'
    exact h a (mem_insert _ _) t ht'
  apply hd.not_ge
  have hx {z : ℂ} (hz : z ∈ closedWake a d r) := trap hw ht w hr h hh hz
  apply diam_le_of_forall_dist_le (by positivity)
  intro x h₁ y h₂
  rw [two_mul]
  exact (dist_triangle_right x y w).trans (add_le_add (hx h₁) (hx h₂))

theorem first_exit (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ L > (0:ℝ), ∃ N : ℕ, ∀ q ≥ N, ∀ m ≥ N, ∀ {P Q : Root},
    P.point = plane q 0 → Q ≠ cusp → (Q.point = plane m 0 ∨ Q.point = conj (plane m 0)) →
    ∀ {a d n}, WakeData a d n (P.tune Q).point →
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ T > L,
      2*T < (q:ℝ)^3 * (m:ℝ)^2 * diam (closedWake a d (P.tune Q).point) →
      ∃ y ∈ ({a,d} : Set ℝ), ∃ s ∈ Ioo (0:ℝ) (ε*top q m),
        (q:ℝ)^3 * (m:ℝ)^2 * dist (parameterRay (direction y) s) (plane q (e/m)) = T ∧
        ∀ u ∈ Ioc s (top q m),
          (q:ℝ)^3 * (m:ℝ)^2 * dist (parameterRay (direction y) u) (plane q (e/m)) < T := by
  obtain ⟨L,hL,N,hN⟩ := section_bound ε hε hε'
  refine ⟨L,hL,N+1,?_⟩
  intro q hq m hm P Q hp hg hq' a d n hw
  obtain ⟨e,he,hu⟩ := hN q (by omega) m (by omega) hp hg hq' hw
  refine ⟨e,he,?_⟩
  intro T hT hd
  have h₀ : 0 < top q m := by unfold top;positivity
  have h₁ : top q m ∈ Icc (ε*top q m) (top q m) :=
    right_mem_Icc.mpr (mul_le_of_le_one_left h₀.le hε')
  have hq₀ : 0 < q := by omega
  have hm₀ : 0 < m := by omega
  have hc : 0 < (q:ℝ)^3*(m:ℝ)^2 := by positivity
  have hT' := hL.trans hT
  have hh (y : ℝ) (hy : y ∈ Ioo a d) :
      dist (parameterRay (direction y) (top q m)) (plane q (e/m)) ≤ T/((q:ℝ)^3*(m:ℝ)^2) := by
    rw [le_div_iff₀' hc]
    exact (hu _ h₁ y (Ioo_subset_Icc_self hy)).trans hT.le
  obtain ⟨y,hy,t,ht,hg⟩ := ray_witness hw h₀ (by positivity) hh
    (by rw [← mul_div_assoc,div_lt_iff₀' hc];exact hd)
  have hy' : y ∈ Icc a d := by
    have hl := (SatelliteNesting.root_portrait hw).2.choose_spec.lower.le
    simp only [mem_insert_iff,mem_singleton_iff] at hy
    rcases hy with rfl|rfl
    · exact left_mem_Icc.mpr hl
    exact right_mem_Icc.mpr hl
  obtain ⟨s,hs,he',hh'⟩ := last_crossing
    (f := fun t => (q:ℝ)^3*(m:ℝ)^2 * dist (parameterRay (direction y) t) (plane q (e/m)))
    (continuousOn_const.mul (continuous_dist.comp_continuousOn
      ((parameter_ray_continuous (direction_norm y)).prodMk continuousOn_const)))
    ht ((div_lt_iff₀' hc).mp hg) ((hu _ h₁ _ hy').trans_lt hT)
  refine ⟨y,hy,s,⟨hs.1,?_⟩,he',hh'⟩
  exact lt_of_not_ge fun h => hT.not_ge (he' ▸ hu s ⟨h,hs.2⟩ y hy')

end LeanLibrary.SecondAccessCap
