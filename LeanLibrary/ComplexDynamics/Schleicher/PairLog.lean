module

public import LeanLibrary.ComplexDynamics.Schleicher.Decoration

/-! Separation by parameter rays landing together. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.MandelbrotConnected LeanLibrary.Tuning LeanLibrary.ParameterHeight
open LeanLibrary.ParameterLevels LeanLibrary.GreenContinuity LeanLibrary.WakeBoundary
open LeanLibrary.Tuning.Root LeanLibrary.FiniteRayCuts LeanLibrary.SectorCoordinates
open LeanLibrary.CommonParameterTip LeanLibrary.Tuning.CriticalRay LeanLibrary.LogSeparation
open LeanLibrary.DoublingLog LeanLibrary.WindowFrontier LeanLibrary.SlitRatio
open LeanLibrary.CriticalCoordinate LeanLibrary.ExteriorRatioLog

variable {z u v r s : ℂ} {M : Set ℂ}
variable {R : Root} {α β : ℝ} {a b : ℂ}
variable {K : Set ℂ}
variable {S T W : Set ℂ} {l t q : ℝ} {G : ℂ → ℂ}

private theorem log_along_trace (hu : ‖u‖ = 1) (hl : ParameterLands u r)
    (hk : IsCompact K) (hi : K ⊆ (closedTrace u r)ᶜ)
    (ht : 0 < t) (hb : b ∈ levelCurve t) (hh : ∀ z ∈ K, parameterHeight z < t) :
    HasRatioLog r b K := by
  have hc : IsPreconnected (closedTrace u r) := by
    have hc : IsPreconnected (parameterTrace u) :=
      isPreconnected_Ioi.image _ (parameter_ray_continuous hu)
    exact hc.subset_closure (subset_insert _ _) (insert_subset (trace_tip hl) subset_closure)
  have he : IsPreconnected (closedTrace u r ∪ levelCurve t) := by
    exact hc.union (parameterRay u t) (Or.inr ⟨t,ht,rfl⟩) (parameter_ray_height hu ht)
      (connected_level ht).2
  have hm : r ∈ Kᶜ := fun h => hi h (mem_insert _ _)
  have hsub : closedTrace u r ∪ levelCurve t ⊆ Kᶜ := by
    rintro z (h|h) hz
    · exact hi hz h
    · exact (hh z hz).ne h
  have hb' := he.subset_connectedComponentIn (Or.inl (mem_insert _ _)) hsub (Or.inr hb)
  obtain ⟨L,hL,hE,_⟩ := exterior_ratio_log hk.isClosed.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hm) hb'
  have hs : K ⊆ (connectedComponentIn Kᶜ r)ᶜ := fun _ hz h => connectedComponentIn_subset _ _ h hz
  exact ⟨L,hL.mono hs,fun z hz => hE z (hs hz)⟩

private theorem join_logs (hS : IsClosed S) (hT : IsClosed T)
    (hs : HasRatioLog r b (K ∪ S)) (ht : HasRatioLog r b (K ∪ T))
    (hk : IsConnected K) (hi : S ∩ T ⊆ K) : HasRatioLog r b (S ∪ T) := by
  obtain ⟨L,hL,eL⟩ := hs
  obtain ⟨G,hG,eG⟩ := ht
  have hc : ContinuousOn (fun z => L z - G z) K :=
    (hL.mono subset_union_left).sub (hG.mono subset_union_left)
  obtain ⟨a,ha,he⟩ := constant_log hk hc (by
    intro z hz
    rw [Complex.exp_sub,← show Complex.exp (G z) = Complex.exp (L z) from
      (eG z (Or.inl hz)).trans (eL z (Or.inl hz)).symm,div_self (Complex.exp_ne_zero _)])
  apply closed_union_log (L := L) (M := fun z => G z + a) hS hT
    (hL.mono subset_union_right) ((hG.mono subset_union_right).add continuousOn_const)
  · intro z hz
    rw [← he z (hi hz)]
    ring
  · exact fun z hz => eL z (Or.inr hz)
  · intro z hz
    rw [Complex.exp_add,ha,mul_one,eG z (Or.inr hz)]

private theorem loop_phase (q : ℝ) : paramPhase (levelLoop q) = direction q :=
  trace_phase (direction_norm _) (loop_data _).2.2

private theorem covers_level (l q : ℝ) :
    levelCurve 1 ⊆ levelLoop '' Icc l q ∪ levelLoop '' Icc q (l+1) := by
  intro z hz
  change parameterHeight z = 1 at hz
  have he : z ∈ escapingParameters := fun h =>
    one_ne_zero (hz.symm.trans ((height_membership z).mpr h))
  obtain ⟨hu,_,ha⟩ := phase_inverse he
  obtain ⟨s,_,hs⟩ := normalized_direction hu
  obtain ⟨t,ht,ht'⟩ := lift_angle s l
  have heq : levelLoop t = z := by
    unfold levelLoop
    rwa [ht',hs,← hz]
  rcases le_total t q with h|h
  · exact Or.inl ⟨t,⟨ht.1,h⟩,heq⟩
  exact Or.inr ⟨t,⟨h,ht.2.le⟩,heq⟩

private theorem overlap_level (hl : levelLoop l ∈ K) (hq : levelLoop q ∈ K) :
    levelLoop '' Icc l q ∩ levelLoop '' Icc q (l+1) ⊆ K := by
  rintro z ⟨⟨s,hs,rfl⟩,t,ht,he⟩
  have he' : direction t = direction s := by rw [← loop_phase,he,loop_phase]
  by_cases hh : s = l
  · rwa [hh]
  by_cases ht' : t = q
  · rwa [← he,ht']
  exact (arc_end_distinct (hs.2.trans_lt (lt_of_le_of_ne ht.1 (Ne.symm ht')))
    (show t < s+1 by linarith [hs.1.lt_of_ne (Ne.symm hh),ht.2]) he'.symm).elim

private theorem avoids_trace (hu : r ∈ mandelbrotSet) (ha : α < l) (hb : q < α+1) :
    levelLoop '' Icc l q ⊆ (closedTrace (direction α) r)ᶜ := by
  rintro _ ⟨s,hs,rfl⟩ (he|he)
  · exact (parameter_ray_coord (direction_norm s) one_pos).1 (show levelLoop s ∈ mandelbrotSet
      from (show levelLoop s = r from he).symm ▸ hu)
  exact arc_end_distinct (ha.trans_le hs.1) (hs.2.trans_lt hb)
    ((trace_phase (direction_norm α) he).symm.trans (loop_phase s))

/-- The two angular intervals cannot be joined off the two closed rays.
A compact path together with each half of a level curve admits a ratio
logarithm, using the other ray to reach high potential. The two logs
would glue around the entire level curve, contradicting winding. -/
theorem probes_apart (ha : ParameterLands (direction α) r)
    (hb : ParameterLands (direction β) r) (hl : l ∈ Ioo α β) (hq : q ∈ Ioo β (α+1))
    (hk : IsCompact K) (hc : IsConnected K) (hi : K ⊆ (wakeBoundary α β r)ᶜ)
    (hx : levelLoop l ∈ K) (hy : levelLoop q ∈ K) : False := by
  have hr := tip_member (direction_norm _) ha
  obtain ⟨R,hR⟩ := hk.bddAbove_image continuous_parameter_height.continuousOn
  let t := max R 1 + 1
  have ht : 1 < t := by unfold t; linarith [le_max_right R (1:ℝ)]
  have ht' : 0 < t := by linarith
  let b := parameterRay (direction α) t
  have hb' : parameterHeight b = t := parameter_ray_height (direction_norm _) ht'
  have H (s v : ℝ) : ∀ z ∈ K ∪ levelLoop '' Icc s v, parameterHeight z < t := by
    rintro z (h|⟨a,_,rfl⟩)
    · exact lt_of_le_of_lt (show parameterHeight z ≤ R from hR (mem_image_of_mem _ h))
        ((le_max_left R (1:ℝ)).trans_lt (lt_add_one _))
    exact (parameter_ray_height (direction_norm a) one_pos).trans_lt ht
  have cp (s v : ℝ) : IsCompact (levelLoop '' Icc s v) := isCompact_Icc.image (loop_data 0).1
  have he := log_along_trace (direction_norm _) ha (hk.union (cp l q))
    (union_subset (fun _ hz h => hi hz (Or.inl h)) (avoids_trace hr hl.1 hq.2)) ht' hb' (H _ _)
  have hf := log_along_trace (direction_norm _) hb (hk.union (cp q (l+1)))
    (union_subset (fun _ hz h => hi hz (Or.inr h)) (avoids_trace hr hq.1 (by linarith [hl.2])))
    ht' hb' (H _ _)
  obtain ⟨L,hL,hE⟩ := join_logs (cp _ _).isClosed (cp _ _).isClosed he hf hc (overlap_level hx hy)
  let W := {z | parameterHeight z < 1}
  have hw : IsOpen W := isOpen_lt continuous_parameter_height continuous_const
  have hi' : closure W ⊆ greenBody 1 :=
    closure_minimal (fun z hz => (show parameterHeight z < 1 from hz).le) (compact_body zero_le_one).isClosed
  have hsub : frontier W ⊆ levelLoop '' Icc l q ∪ levelLoop '' Icc q (l+1) :=
    (frontier_lt_subset_eq continuous_parameter_height continuous_const).trans (covers_level _ _)
  exact boundary_log_obstruction hw
    ((compact_body zero_le_one).isBounded.subset (subset_closure.trans hi'))
    (((height_membership _).mpr hr).trans_lt zero_lt_one)
    (fun h => ht.not_ge (hb' ▸ (show parameterHeight b ≤ 1 from hi' h)))
    (hL.mono hsub) (fun _ hz => hE _ (hsub hz))

end LeanLibrary.Schleicher
