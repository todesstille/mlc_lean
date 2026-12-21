module

public import LeanLibrary.ComplexDynamics.SharpSecondCap.Cones

/-! SharpSecondCap — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SharpSecondCap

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

open LeanLibrary.SecondAccessCap

open LeanLibrary.TunedRayOffsets

open LeanLibrary.TruncatedWake (last_crossing)

/-- At the last exit the Green height divided by the exact offset
scale can be made arbitrarily small. The selected edge still has
the same estimate on the whole preceding ray segment. -/
theorem first_edge_exit (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ L > (0:ℝ), ∃ N : ℕ, ∀ q ≥ N, ∀ m ≥ N, ∀ {P Q : Root},
    P.point = plane q 0 → Q ≠ cusp → (Q.point = plane m 0 ∨ Q.point = conj (plane m 0)) →
    ∀ {a d n}, WakeData a d n (P.tune Q).point →
    ∃ x ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ ∀ T > L,
      2*T < (q:ℝ)^3 * (m:ℝ)^2 * diam (closedWake a d (P.tune Q).point) →
      ∃ r ∈ ({1,(2:ℝ)^q} : Set ℝ), ∃ s ∈ Ioo (0:ℝ) (ε*(r/2^(q*m))),
        let v := direction (x+σ*r*firstAngle (q*m))
        v ∈ parameterAccess (P.tune Q).point ∧
        (q:ℝ)^3 * (m:ℝ)^2 * dist (parameterRay v s) (plane q (e/m)) = T ∧
        ∀ u ∈ Ioc s (top q m),
          (q:ℝ)^3 * (m:ℝ)^2 * dist (parameterRay v u) (plane q (e/m)) < T := by
  obtain ⟨L,hL,N,hN⟩ := cone_bound ε hε
  refine ⟨L,hL,N+4,?_⟩
  intro q hq m hm P Q hp hg hq' a d n hw
  obtain ⟨x,hx,σ,hσ,hv⟩ := TunedRayOffsets.primary (by omega) hp (by omega) hg hq'
  obtain ⟨e,he,hu⟩ := hN q (by omega) m (by omega) _ hx
  refine ⟨x,hx,σ,hσ,e,he,?_⟩
  intro T hT hd
  have h₀ : 0 < top q m := by unfold top;positivity
  have h₁ : top q m ∈ Icc (ε/2^(q*m)) (top q m) := by
    refine right_mem_Icc.mpr ?_
    rw [top,← one_div]
    exact (div_le_div_of_nonneg_right hε' (by positivity : 0 ≤ (2:ℝ)^(q*m))).trans
      (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left q (Nat.sub_le m 2))))
  have hc : 0 < (q:ℝ)^3*(m:ℝ)^2 := by
    have hh : 0 < q := by omega
    have hh' : 0 < m := by omega
    positivity
  have hT' := hL.trans hT
  have hw' (y : ℝ) (hy : y ∈ Ico (0:ℝ) 1) (hy' : direction y ∈ parameterAccess (P.tune Q).point) :
      dist y x < top q m := by
    obtain ⟨r,hr,hf⟩ := hv _ hy'
    obtain ⟨_,ha,hb,hc'⟩ := shift (m := m) (by omega) (by omega) hx hσ hr
    rw [unit_lift_unique hy hc' hf,Real.dist_eq]
    exact ha.trans_le hb
  have hh (y : ℝ) (hy : y ∈ Icc a d) :
      (q:ℝ)^3*(m:ℝ)^2 * dist (parameterRay (direction y) (top q m)) (plane q (e/m)) ≤ L := by
    obtain ⟨z,hz,hz'⟩ := interior hw hw' hy
    rw [← hz]
    exact hu _ h₁ z (hz'.le.trans (le_mul_of_one_le_left h₀.le
      ((one_le_div hε).mpr (by linarith))))
  have hb (y : ℝ) (hy : y ∈ Ioo a d) :
      dist (parameterRay (direction y) (top q m)) (plane q (e/m)) ≤ T/((q:ℝ)^3*(m:ℝ)^2) := by
    rw [le_div_iff₀' hc]
    exact (hh _ (Ioo_subset_Icc_self hy)).trans hT.le
  obtain ⟨y,hy,t,ht,hg⟩ := ray_witness hw h₀ (by positivity) hb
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
    ht ((div_lt_iff₀' hc).mp hg) ((hh _ hy').trans_lt hT)
  have hy'' : direction y ∈ parameterAccess (P.tune Q).point := by
    rw [root_access hw]
    simp only [mem_insert_iff,mem_singleton_iff] at hy ⊢
    exact hy.imp (congrArg direction) (congrArg direction)
  obtain ⟨r,hr,hf⟩ := hv _ hy''
  refine ⟨r,hr,s,⟨hs.1,?_⟩,by dsimp only; rw [← hf]; exact ⟨hy'',he',hh'⟩⟩
  obtain ⟨hr',ha,_,_⟩ := shift (m := m) (by omega) (by omega) hx hσ hr
  by_contra! h
  have h₂ : ε / 2^(q*m) ≤ s := by
    refine le_trans ?_ h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hε.le hr') (by positivity)
  have h₃ : |x+σ*r*firstAngle (q*m)-x| ≤ 2/ε*s := by
    apply ha.le.trans
    rw [div_mul_eq_mul_div,le_div_iff₀ hε]
    linarith
  have hk := hu s ⟨h₂,hs.2⟩ _ h₃
  rw [← hf,he'] at hk
  exact hT.not_ge hk

end LeanLibrary.SharpSecondCap
