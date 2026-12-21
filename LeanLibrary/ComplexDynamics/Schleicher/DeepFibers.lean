module

public import LeanLibrary.ComplexDynamics.Schleicher.HighCopies

/-! Rational and periodic fibers at parameters with arbitrarily
high marked returns. The intersection may be nondegenerate. -/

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

theorem deep_of_roots (h : ∀ N : ℕ, ∃ P : Root, N < P.time ∧ x ∈ P.locus) :
    DeepReturns x := by
  intro N
  obtain ⟨P,hp,hi⟩ := h (max 1 N)
  have he : P ≠ cusp := Root.nontrivial.mp (by omega)
  let F := frame he
  rw [P.locus_eq F.wake] at hi
  exact ⟨_,_,_,_,F.wake,by have := F.length; omega,hi⟩

theorem deep_under_tuning (P : Root) (x : mandelbrotSet) :
    DeepReturns (P.onM x) ↔ DeepReturns x := by
  constructor
  · intro hx
    have hp : (P.onM x:ℂ) ∈ P.locus := by rw [← P.range_onM]; exact ⟨x,rfl⟩
    apply deep_of_roots
    intro N
    obtain ⟨R,hr,hi⟩ := deeper_factor hx hp N
    rw [← (P.tune R).range_onM,onM_comp] at hi
    obtain ⟨z,hz⟩ := hi
    have he : R.onM z = x := P.closedEmbedding_onM.injective (Subtype.ext hz)
    exact ⟨R,hr,by rw [← R.range_onM]; exact ⟨z,congrArg Subtype.val he⟩⟩
  intro hx
  apply deep_of_roots
  intro N
  obtain ⟨R,hr,hi,_⟩ := deep_root hx N
  rw [← R.range_onM] at hi
  obtain ⟨z,hz⟩ := hi
  refine ⟨P.tune R,by rw [tune_time]; exact hr.trans_le (Nat.le_mul_of_pos_left _ P.positive),?_⟩
  rw [← (P.tune R).range_onM,onM_comp]
  exact ⟨z,congrArg (fun y => (P.onM y:ℂ)) (Subtype.ext hz)⟩

theorem periodic_inside (hx : DeepReturns x) (hi : x ∈ P.locus) :
    periodicFiber x ⊆ P.locus := by
  rw [← P.range_onM] at hi
  obtain ⟨y,rfl⟩ := hi
  rw [deep_transport P y ((deep_under_tuning P y).mp hx),← P.range_onM]
  rintro _ ⟨z,_,rfl⟩
  exact ⟨z,rfl⟩

theorem high_avoids_tip {q : ℚ} (hl : ParameterLands (direction q) r) :
    ∃ N : ℕ, ∀ P : Root, N < P.time → r ∉ P.locus := by
  by_contra! h
  exact deep_no_landing (deep_of_roots h) q hl

private theorem misses_connector (hr : r ∉ P.locus) (hs : s ∉ P.locus)
    (hc : Connector r s B) : ∀ z ∈ P.locus, z ∉ B := by
  intro z hz hb
  rcases hc with ⟨_,rfl⟩ | ⟨f,hf,_,h₀,h₁,hi,rfl⟩
  · exact hr ((mem_singleton_iff.mp hb) ▸ hz)
  obtain ⟨t,rfl⟩ := hb
  have ha : f 0 ∉ P.locus := h₀.symm ▸ hr
  have hb : f 1 ∉ P.locus := h₁.symm ▸ hs
  have hu : univ ⊆ f ⁻¹' P.locus := by
    refine closed_whole isPreconnected_univ (subset_univ _)
      (P.locus_compact.isClosed.preimage hf) ⟨t,hz⟩ ?_
    intro z hz
    have hd := hi z (by rintro rfl; exact ha hz) (by rintro rfl; exact hb hz)
    have hg : f z ∈ interior P.locus := by
      by_contra he
      have hw : f z ∈ frontier P.locus := ⟨subset_closure hz,he⟩
      exact (P.locus_frontier.subset hw).2.2 hd
    exact mem_nhdsWithin_of_mem_nhds (hf.continuousAt (mem_interior_iff_mem_nhds.mp hg))
  exact ha (hu (mem_univ _))

/-- The threshold is uniform over all copies and points for this line. -/
theorem high_avoids_line (hb : Line B) :
    ∃ N : ℕ, ∀ P : Root, N < P.time → Disjoint P.locus B := by
  obtain ⟨a,b,r,s,J,_,ha,hb,hj,rfl⟩ := hb
  obtain ⟨i,hi⟩ := high_avoids_tip ha
  obtain ⟨j,hj'⟩ := high_avoids_tip hb
  refine ⟨max i j,fun P hp => disjoint_left.mpr ?_⟩
  have hr := hi P (by omega)
  have hs := hj' P (by omega)
  rintro z hz ((h|h)|h)
  · exact away_from_trace (direction_norm _) (P.locus_subset hz) (fun (he : z = r) => hr (he ▸ hz)) h
  · exact away_from_trace (direction_norm _) (P.locus_subset hz) (fun (he : z = s) => hs (he ▸ hz)) h
  exact misses_connector hr hs hj z hz h

/-- It suffices to share arbitrarily high copies. -/
theorem fiber_of_shared (h : ∀ N : ℕ, ∃ P : Root, N < P.time ∧ x ∈ P.locus ∧ y ∈ P.locus) :
    y ∈ fiber x := by
  obtain ⟨P,_,_,hp⟩ := h 0
  refine ⟨P.locus_subset hp,?_⟩
  rintro ⟨B,hB,_,_,hn⟩
  obtain ⟨N,hN⟩ := high_avoids_line hB
  obtain ⟨Q,hq,hx,hy⟩ := h N
  exact hn (Q.locus_connected.isPreconnected.subset_connectedComponentIn hx
    (show Q.locus ⊆ Bᶜ from fun _ hz => disjoint_left.mp (hN Q hq) hz) hy)

theorem deep_fibers (hx : DeepReturns x) :
    fiber x = periodicFiber x ∧ fiber x = ⋂ P : Root, ⋂ (_ : x ∈ P.locus), P.locus := by
  let L := ⋂ P : Root, ⋂ (_ : x ∈ P.locus), P.locus
  have ha := fiber_subset_periodic (deep_member hx)
  have hb : periodicFiber x ⊆ L := by
    exact subset_iInter fun _ => subset_iInter fun h => periodic_inside hx h
  have hc : L ⊆ fiber x := by
    intro y hy
    refine fiber_of_shared fun N => ?_
    obtain ⟨P,hp,hi,_⟩ := deep_root hx N
    exact ⟨P,hp,hi,mem_iInter.mp (mem_iInter.mp hy P) hi⟩
  exact ⟨Subset.antisymm ha (hb.trans hc),Subset.antisymm (ha.trans hb) hc⟩

theorem deep_fiber_iff (hx : DeepReturns x) :
    y ∈ fiber x ↔ ∀ N : ℕ, ∃ P : Root, N < P.time ∧ x ∈ P.locus ∧ y ∈ P.locus := by
  refine ⟨fun hy N => ?_,fiber_of_shared⟩
  obtain ⟨P,hp,hi,_⟩ := deep_root hx N
  exact ⟨P,hp,hi,periodic_inside hx hi ((deep_fibers hx).1.subset hy)⟩

theorem same_deep_fiber (hx : DeepReturns x) (hy : y ∈ fiber x) :
    DeepReturns y ∧ fiber y = fiber x := by
  have ha := (deep_fiber_iff hx).mp hy
  have hd : DeepReturns y := deep_of_roots (fun N => by
    obtain ⟨P,hp,_,hi⟩ := ha N; exact ⟨P,hp,hi⟩)
  have hxy : x ∈ fiber y := fiber_of_shared (fun N => by
    obtain ⟨P,hp,hi,hj⟩ := ha N; exact ⟨P,hp,hj,hi⟩)
  refine ⟨hd,?_⟩
  have hs : ∀ P : Root, x ∈ P.locus ↔ y ∈ P.locus := fun P =>
    ⟨fun hp => periodic_inside hx hp ((deep_fibers hx).1.subset hy),
     fun hp => periodic_inside hd hp ((deep_fibers hd).1.subset hxy)⟩
  rw [(deep_fibers hd).2,(deep_fibers hx).2]
  ext z
  simp only [mem_iInter,hs]

/-- Exact image of the whole rational fiber for every finite tuning,
also in the presence of a nontrivial fiber. -/
theorem tuning_deep_fiber (P : Root) (x : mandelbrotSet) (hx : DeepReturns x) :
    fiber (P.onM x) = {z | ∃ y : mandelbrotSet, (y:ℂ) ∈ fiber x ∧ (P.onM y:ℂ) = z} := by
  rw [(deep_fibers ((deep_under_tuning P x).mpr hx)).1,(deep_fibers hx).1,deep_transport P x hx]

theorem tuning_deep_trivial (P : Root) (x : mandelbrotSet) (hx : DeepReturns x) :
    fiber (P.onM x) ⊆ {(P.onM x:ℂ)} ↔ fiber x ⊆ {(x:ℂ)} := by
  rw [(deep_fibers ((deep_under_tuning P x).mpr hx)).1,(deep_fibers hx).1]
  exact deep_periodic_iff P x hx

end LeanLibrary.Schleicher
