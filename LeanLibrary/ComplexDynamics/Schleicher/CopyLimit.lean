module

public import LeanLibrary.ComplexDynamics.Schleicher.DeepFibers

/-! Hausdorff and diameter limits of full copies through a parameter.
The periods need only tend to infinity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.CompactSides LeanLibrary.FiniteFrontierTests LeanLibrary.ParameterRayCuts
open LeanLibrary.MandelbrotConnected LeanLibrary.Tuning

variable {x y z u v r s : ℂ} {B U M : Set ℂ}
open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterHeight LeanLibrary.ParameterLevels
open LeanLibrary.ParameterContinuity LeanLibrary.ExternalUniformization LeanLibrary.DiskRadical
open LeanLibrary.GreenContinuity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.CharacteristicGap LeanLibrary.PeriodicParameterPair LeanLibrary.WakeSeparation
open LeanLibrary.ParabolicRoots LeanLibrary.ExternalUniformization LeanLibrary.MovingRayTurn
open LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting LeanLibrary.FourRayReturn
variable {P Q R : Root} {α β γ δ : ℝ} {a b c d w : ℂ} {m n : ℕ}
open LeanLibrary.GapComponent LeanLibrary.OrbitCut LeanLibrary.FiniteRayCuts LeanLibrary.SectorCoordinates
open LeanLibrary.GapParameters LeanLibrary.TwoWakeSides LeanLibrary.NeutralChords
open LeanLibrary.TrappedReturn LeanLibrary.ReturnLocus LeanLibrary.MilnorGeometry
open LeanLibrary.RayExceptions LeanLibrary.ParabolicAccessPeriod LeanLibrary.CommonParameterTip
open LeanLibrary.ParameterFibers LeanLibrary.PeriodicLanding LeanLibrary.RationalLanding
open LeanLibrary.CriticalReturnTests LeanLibrary.FiniteReturnFrontier LeanLibrary.FiniteCutCore
open LeanLibrary.FiniteSeparation LeanLibrary.CriticalVisits
variable {K E C : Set ℂ}
open LeanLibrary.MovingReturnBoundary LeanLibrary.FiniteBoundaryNeighborhood
open LeanLibrary.CanonicalRays LeanLibrary.SatelliteWakeMark LeanLibrary.ReturnMembership
open LeanLibrary.MarkedStraightening
open LeanLibrary.PhaseCoincidence
open LeanLibrary.SatelliteSimplicity LeanLibrary.ExteriorLogarithm
open LeanLibrary.SatelliteTower LeanLibrary.TowerCriticalVisits LeanLibrary.MilnorUniformization
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait LeanLibrary.RationalAttachments
variable {p : ℕ → ℕ} {B' : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i : ℕ} {S : ∀ i, LevelSector p B' θ roots i}
open LeanLibrary.Tuning.CriticalRay LeanLibrary.PeriodicParameterLanding LeanLibrary.FreeComponents
open LeanLibrary.RayPersistence

open LeanLibrary.OutsideGap LeanLibrary.FarAsymptotic LeanLibrary.AngleItinerary
open LeanLibrary.SectorProbe LeanLibrary.ExteriorSector LeanLibrary.OrientedSectors
open LeanLibrary.PeriodicDirections
variable {g : ℂ → ℂ}
open LeanLibrary.WindowPullback LeanLibrary.WindowFrontier LeanLibrary.ExternalApproximants
variable {j k : ℕ} {e f q : ℝ}

open LeanLibrary.ClosedRay LeanLibrary.SemicircleLift LeanLibrary.DoublingGaps
open LeanLibrary.CyclicOrder LeanLibrary.DistinctLandingDensity
open LeanLibrary.PeriodicSeparation

/-- The upper inclusion is uniform over all high copies through x.
The lower inclusion holds for every copy by periodic_inside. -/
theorem high_in_neighborhood (hx : DeepReturns x) (ho : IsOpen U) (hu : fiber x ⊆ U) :
    ∃ N : ℕ, ∀ P : Root, N ≤ P.time → x ∈ P.locus → P.locus ⊆ U := by
  by_contra! h
  simp only [not_subset] at h
  choose P hP hi z hz hn using h
  obtain ⟨y,hy,φ,hφ,ht⟩ := (isCompact_mandelbrotSet.diff ho).tendsto_subseq
    (x := z) (fun j => ⟨(P j).locus_subset (hz j),hn j⟩)
  apply hy.2
  apply hu
  rw [(deep_fibers hx).2]
  refine mem_iInter.mpr fun Q => mem_iInter.mpr fun hq => ?_
  obtain ⟨N,hN⟩ := high_copies_inside hq
  apply Q.locus_compact.isClosed.mem_of_tendsto ht
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop N)] with j hj
  exact hN _ (hj.trans (hP _)) (hi _) (deep_nonparabolic hx _) (hz _)

theorem high_convergence (hx : DeepReturns x) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ P : Root, N ≤ P.time → x ∈ P.locus →
      fiber x ⊆ P.locus ∧ P.locus ⊆ thickening ε (fiber x) ∧
      hausdorffDist P.locus (fiber x) ≤ ε ∧ diam P.locus ≤ diam (fiber x) + 2*ε := by
  obtain ⟨N,hN⟩ := high_in_neighborhood hx isOpen_thickening (self_subset_thickening hε _)
  refine ⟨N,fun P hp hi => ?_⟩
  have ha := ((deep_fibers hx).1.subset.trans (periodic_inside hx hi))
  have hb := hN P hp hi
  refine ⟨ha,hb,hausdorffDist_le_of_mem_dist hε.le ?_ ?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp (hb hy)
    exact ⟨z,hz,hd.le⟩
  · exact fun y hy => ⟨y,ha hy,by simpa using hε.le⟩
  · exact (diam_mono hb (P.locus_compact.isBounded.subset ha).thickening).trans
      (diam_thickening_le _ hε.le)

theorem copies_limit {ι : Type*} {L : Filter ι} [L.NeBot] {A : ι → Root}
    (hi : ∀ᶠ i in L, x ∈ (A i).locus) (hp : Tendsto (fun i => (A i).time) L atTop) :
    DeepReturns x ∧ Tendsto (fun i => hausdorffDist (A i).locus (fiber x)) L (𝓝 0) ∧
      Tendsto (fun i => diam (A i).locus) L (𝓝 (diam (fiber x))) := by
  have hx : DeepReturns x := by
    refine deep_of_roots fun N => ?_
    obtain ⟨i,hi,hj⟩ := (hi.and (hp.eventually (eventually_gt_atTop N))).exists
    exact ⟨A i,hj,hi⟩
  refine ⟨hx,Metric.tendsto_nhds.mpr ?_,Metric.tendsto_nhds.mpr ?_⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := high_convergence hx (half_pos hε)
    filter_upwards [hi,hp.eventually (eventually_ge_atTop N)] with i hi hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
    exact (hN _ hn hi).2.2.1.trans_lt (half_lt_self hε)
  · intro ε hε
    obtain ⟨N,hN⟩ := high_convergence hx (show 0 < ε/3 by positivity)
    filter_upwards [hi,hp.eventually (eventually_ge_atTop N)] with i hi hn
    obtain ⟨ha,_,_,hb⟩ := hN _ hn hi
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (diam_mono ha (A i).locus_compact.isBounded))]
    linarith

theorem shrinking_iff_fiber {ι : Type*} {L : Filter ι} [L.NeBot] {A : ι → Root}
    (hi : ∀ᶠ i in L, x ∈ (A i).locus) (hp : Tendsto (fun i => (A i).time) L atTop) :
    Tendsto (fun i => diam (A i).locus) L (𝓝 0) ↔ fiber x = {x} := by
  obtain ⟨hx,_,hd⟩ := copies_limit hi hp
  refine ⟨fun h => ?_,fun h => by rwa [h,diam_singleton] at hd⟩
  have he := tendsto_nhds_unique hd h
  have hm := mem_fiber (deep_member hx)
  refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.mpr hm)
  have hb : Bornology.IsBounded (fiber x) :=
    isCompact_mandelbrotSet.isBounded.subset (fun _ hz => hz.1)
  exact mem_singleton_iff.mpr (dist_le_zero.mp (he ▸ dist_le_diam_of_mem hb hy hm))

theorem shared_copies {ι : Type*} {A : ι → Root}
    (hi : ∀ i, x ∈ (A i).locus) (hp : ∀ N : ℕ, ∃ i, N < (A i).time) :
    fiber x = ⋂ i, (A i).locus := by
  have hx : DeepReturns x := deep_of_roots (fun N => by
    obtain ⟨i,h⟩ := hp N; exact ⟨A i,h,hi i⟩)
  refine Subset.antisymm (subset_iInter fun i =>
    (deep_fibers hx).1.subset.trans (periodic_inside hx (hi i))) (fun y hy => ?_)
  refine fiber_of_shared fun N => ?_
  obtain ⟨i,h⟩ := hp N
  exact ⟨A i,h,hi i,mem_iInter.mp hy i⟩

theorem small_copies_deep (h : ∀ ε : ℝ, 0 < ε → ∃ P : Root, x ∈ P.locus ∧ diam P.locus < ε) :
    DeepReturns x ∧ fiber x = {x} := by
  have hm : 0 < diam mandelbrotSet := diam_pos
    ⟨0,zero_mem_mandelbrotSet,1/4,cusp_parameter,by norm_num⟩ isCompact_mandelbrotSet.isBounded
  have hx : DeepReturns x := by
    apply small_deep
    intro ε hε
    obtain ⟨P,hi,hd⟩ := h (min ε (diam mandelbrotSet)) (lt_min hε hm)
    have he : P ≠ cusp := by
      rintro rfl
      rw [cusp_locus] at hd
      exact lt_irrefl _ (lt_min_iff.mp hd).2
    have hw := (frame he).wake
    rw [P.locus_eq hw] at hi hd
    have hb := (return_locus_compact hw).1.isBounded
    exact ⟨_,_,_,_,hw,hi,
      (diam_mono (connectedComponentIn_subset _ _) hb).trans_lt (lt_min_iff.mp hd).1,
      (diam_mono (connectedComponentIn_subset _ _) hb).trans_lt (lt_min_iff.mp hd).1⟩
  refine ⟨hx,Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.mpr (mem_fiber (deep_member hx)))⟩
  apply mem_singleton_iff.mpr
  by_contra hn
  obtain ⟨P,hi,hd⟩ := h _ (dist_pos.mpr hn)
  exact hd.not_ge (dist_le_diam_of_mem P.locus_compact.isBounded
    (periodic_inside hx hi ((deep_fibers hx).1.subset hy)) hi)

open LeanLibrary.DecreasingContinua
/-- The shrinking-copy implication, including any fixed preliminary
tuning, with both fiber statements in the original parameter plane. -/
theorem local_of_shrinking {A : ℕ → Root} (ha : Antitone fun i => (A i).locus)
    (hd : Tendsto (fun i => diam (A i).locus) atTop (𝓝 0)) :
    ∃ x, (⋂ i, (A i).locus) = {x} ∧ periodicFiber x = {x} ∧ fiber x = {x} ∧
      ConnectedAtPoint mandelbrotSet x := by
  obtain ⟨x,hi⟩ := nested_nonempty ha (fun i => (A i).locus_compact)
    (fun i => (A i).locus_connected.nonempty)
  have hh (ε : ℝ) (hε : 0 < ε) : ∃ P : Root, x ∈ P.locus ∧ diam P.locus < ε := by
    obtain ⟨i,h⟩ := (hd.eventually (gt_mem_nhds hε)).exists
    exact ⟨A i,mem_iInter.mp hi i,h⟩
  obtain ⟨hx,hf⟩ := small_copies_deep hh
  refine ⟨x,Subset.antisymm ?_ (singleton_subset_iff.mpr hi),(deep_fibers hx).1.symm.trans hf,hf,
    local_at_trivial_fiber (deep_member hx) hf.subset⟩
  intro y hy
  apply mem_singleton_iff.mpr
  by_contra hn
  obtain ⟨i,h⟩ := (hd.eventually (gt_mem_nhds (dist_pos.mpr hn))).exists
  exact h.not_ge (dist_le_diam_of_mem (A i).locus_compact.isBounded
    (mem_iInter.mp hy i) (mem_iInter.mp hi i))

end LeanLibrary.Schleicher
