module

public import LeanLibrary.ComplexDynamics.Schleicher.Tuning

/-! Continua cut out by periodic rays and the finite critical-orbit tests. -/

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

private theorem trim {W : Set ℂ} (hw : mandelbrotSet ∩ frontier W = {r})
    (hc : IsConnected C) (hi : C ⊆ mandelbrotSet)
    (hx : x ∈ C) (hs : x ∈ W) :
    IsConnected (C ∩ insert r (mandelbrotSet ∩ W)) := by
  by_cases hr : r ∈ C
  · have hh : C ∩ frontier W = {r} := by
      refine Subset.antisymm ((inter_subset_inter_left _ hi).trans hw.subset) ?_
      exact singleton_subset_iff.mpr ⟨hr,(hw.symm.subset (mem_singleton _)).2⟩
    have he := hc.image _ (collapse_continuous hh)
    rw [collapse_image hh] at he
    have he' : C ∩ insert r (mandelbrotSet ∩ W) = insert r (C ∩ W) := by
      ext z
      simp only [mem_inter_iff,mem_insert_iff]
      constructor
      · rintro ⟨hz,he | ⟨_,hw'⟩⟩
        · exact Or.inl he
        exact Or.inr ⟨hz,hw'⟩
      rintro (rfl | ⟨hz,hw'⟩)
      · exact ⟨hr,Or.inl rfl⟩
      exact ⟨hz,Or.inr ⟨hi hz,hw'⟩⟩
    rwa [he']
  have ht (z : ℂ) (hz : z ∈ C) (h : z ∈ closure W) : z ∈ interior W := by
    by_contra hn
    have he : z = r := hw.subset ⟨hi hz,h,hn⟩
    exact hr (he ▸ hz)
  have he := hc.isPreconnected.subset_left_of_subset_union
    (isOpen_interior (s := W)) isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun _ h h' => h' (subset_closure (interior_subset h)))
    (fun z hz => or_iff_not_imp_left.mpr (mt (ht z hz)))
    ⟨x,hx,ht x hx (subset_closure hs)⟩
  rw [inter_eq_self_of_subset_left (fun z hz => Or.inr ⟨hi hz,interior_subset (he hz)⟩)]
  exact hc

private def TrimAt (x : ℂ) (K : Set ℂ) : Prop :=
  periodicFiber x ⊆ K ∧ IsClosed K ∧
  ∀ C ⊆ mandelbrotSet, x ∈ C → IsConnected C → IsConnected (C ∩ K)

theorem mem_periodic (hx : x ∈ mandelbrotSet) : x ∈ periodicFiber x := by
  refine ⟨hx,fun h => ?_⟩
  obtain ⟨_,_,_,_,he⟩ := (periodic_iff hx hx).mp h
  exact he Iff.rfl

private theorem trim_exists (hx : x ∈ mandelbrotSet) (hy : y ∈ mandelbrotSet)
    (hh : PeriodicCut x y) : ∃ K, TrimAt x K ∧ IsClosed K ∧ y ∉ K := by
  obtain ⟨Q,g,h₁,h₂,hn⟩ := (periodic_iff hx hy).mp hh
  have aux (W : Set ℂ) (hw : mandelbrotSet ∩ frontier W = {Q.point}) (hs : x ∈ W)
      (ht : y ∉ W) (he : ∀ z, (x ∈ side g ↔ z ∈ side g) → z ∈ W) :
      ∃ K, TrimAt x K ∧ IsClosed K ∧ y ∉ K := by
    have hk := (isCompact_mandelbrotSet.image_of_continuousOn (collapse_continuous hw)).isClosed
    rw [collapse_image hw] at hk
    refine ⟨_,⟨?_,hk,fun _ hi hc hj => trim hw hj hi hc hs⟩,hk,
      fun h => ht ((h.resolve_left h₂).2)⟩
    intro z hz
    by_cases hr : z = Q.point
    · exact Or.inl hr
    refine Or.inr ⟨hz.1,he z ?_⟩
    by_contra h
    exact hz.2 ((periodic_iff hx hz.1).mpr ⟨Q,g,h₁,hr,h⟩)
  have hw : mandelbrotSet ∩ frontier (side g) = {Q.point} := root_in_plane (frame g).wake
  by_cases hs : x ∈ side g
  · exact aux _ hw hs (fun ht => hn (iff_of_true hs ht)) (fun _ he => he.mp hs)
  · exact aux (side g)ᶜ (by rw [frontier_compl,hw]) hs
      (fun ht => hn (iff_of_false hs ht)) (fun _ he => mt he.mpr hs)

private theorem finite_trim (hx : x ∈ mandelbrotSet) {A : Set (Set ℂ)}
    (ha : A.Finite) (ht : ∀ K ∈ A, TrimAt x K) :
    IsConnected (mandelbrotSet ∩ ⋂₀ A) := by
  induction A,ha using Set.Finite.induction_on with
  | empty => simpa using mandelbrot_connected
  | @insert K A _ _ ih =>
    rw [sInter_insert,inter_comm K,← inter_assoc]
    refine (ht K (mem_insert _ _)).2.2 _ inter_subset_left ⟨hx,?_⟩
      (ih (fun _ h => ht _ (mem_insert_of_mem _ h)))
    exact mem_sInter.mpr fun _ h => (ht _ (mem_insert_of_mem _ h)).1 (mem_periodic hx)

theorem periodic_compact (hx : x ∈ mandelbrotSet) : IsCompact (periodicFiber x) := by
  refine isCompact_mandelbrotSet.of_isClosed_subset ?_ (fun _ hz => hz.1)
  apply isClosed_iff_frequently.mpr
  intro y hy
  have hm := isClosed_mandelbrotSet.closure_subset
    (closure_mono (show periodicFiber x ⊆ mandelbrotSet from fun _ hz => hz.1)
      (mem_closure_iff_frequently.mpr hy))
  refine ⟨hm,fun h => ?_⟩
  obtain ⟨K,hK,hc,hne⟩ := trim_exists hx hm h
  exact hne (hc.closure_subset (closure_mono hK.1 (mem_closure_iff_frequently.mpr hy)))

/-- The periodic fiber includes parabolic cut points whenever the
definition of separation requires it. It is always a continuum. -/
theorem periodic_connected (hx : x ∈ mandelbrotSet) : IsConnected (periodicFiber x) := by
  refine ⟨⟨x,mem_periodic hx⟩,connected_core_test (periodic_compact hx) ?_⟩
  intro U ho hu
  obtain ⟨A,hA,hK,he⟩ := compact_exclusions (P := TrimAt x)
    (isCompact_mandelbrotSet.diff ho) (fun y hy =>
      trim_exists hx hy.1 (by by_contra hn; exact hy.2 (hu ⟨hy.1,hn⟩)))
  refine ⟨_,finite_trim hx hA hK,fun y hy =>
    ⟨hy.1,mem_sInter.mpr fun K hk => (hK K hk).1 hy⟩,?_⟩
  intro z hz
  by_contra hn
  obtain ⟨K,hk,hz'⟩ := he _ ⟨hz.1,hn⟩
  exact hz' (mem_sInter.mp hz.2 K hk)

private def Retained (x : ℂ) (K : Set ℂ) : Prop :=
  IsClosed K ∧ x ∈ K ∧ ∃ r, mandelbrotSet ∩ frontier K = {r}

private theorem finite_retained (hc : IsConnected C) (hi : C ⊆ mandelbrotSet)
    (hx : x ∈ C) {A : Set (Set ℂ)} (ha : A.Finite) (ht : ∀ K ∈ A, Retained x K) :
    IsConnected (C ∩ ⋂₀ A) := by
  induction A,ha using Set.Finite.induction_on with
  | empty => simpa using hc
  | @insert K A _ _ ih =>
    rw [sInter_insert,inter_comm K,← inter_assoc]
    obtain ⟨hk,hs,r,hr⟩ := ht K (mem_insert _ _)
    have ht' : ∀ L ∈ A, Retained x L := fun _ h => ht _ (mem_insert_of_mem _ h)
    have h := trim hr (ih ht') (inter_subset_left.trans hi)
      ⟨hx,mem_sInter.mpr fun _ h => (ht' _ h).2.1⟩ hs
    have hr' := hk.frontier_subset ((hr.symm.subset (mem_singleton _)).2)
    have he : C ∩ ⋂₀ A ∩ insert r (mandelbrotSet ∩ K) = C ∩ ⋂₀ A ∩ K := by
      ext z
      exact ⟨fun h => ⟨h.1,h.2.elim (fun e => e.symm ▸ hr') And.right⟩,
        fun h => ⟨h.1,Or.inr ⟨hi h.1.1,h.2⟩⟩⟩
    rwa [he] at h

/-- An arbitrary family of closed sides with a common retained point
cuts a continuum down to a continuum. No local connectivity is needed. -/
theorem retained_continuum (hc : IsConnected C) (hk : IsCompact C)
    (hi : C ⊆ mandelbrotSet) (hx : x ∈ C) {A : Set (Set ℂ)}
    (ht : ∀ K ∈ A, IsClosed K ∧ x ∈ K ∧ ∃ r, mandelbrotSet ∩ frontier K = {r}) :
    IsConnected (C ∩ ⋂₀ A) := by
  refine ⟨⟨x,hx,mem_sInter.mpr fun _ h => (ht _ h).2.1⟩,
    connected_core_test (hk.inter_right (isClosed_sInter fun _ h => (ht _ h).1)) ?_⟩
  intro U ho hu
  obtain ⟨D,hD,hK,he⟩ := compact_exclusions (P := fun K => K ∈ A) (hk.diff ho) (by
    intro z hz
    have hn : z ∉ ⋂₀ A := fun h => hz.2 (hu ⟨hz.1,h⟩)
    rw [mem_sInter] at hn
    push Not at hn
    obtain ⟨K,hk',hne⟩ := hn
    exact ⟨K,hk',(ht _ hk').1,hne⟩)
  refine ⟨_,finite_retained hc hi hx hD (fun K h => ht K (hK K h)),
    inter_subset_inter_right _ (sInter_subset_sInter hK),?_⟩
  intro z hz
  by_contra hn
  obtain ⟨K,hk',hz'⟩ := he _ ⟨hz.1,hn⟩
  exact hz' (mem_sInter.mp hz.2 K hk')

end LeanLibrary.Schleicher
