module

public import LeanLibrary.ComplexDynamics.Schleicher.DeepTips

/-! For every satellite chain, the entire intersection is in a single
rational fiber. No diameter assumption enters. -/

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

private theorem avoid_connector {q l : ℚ} (h : SatelliteChain p B' θ roots)
    (hx : ∀ j, x ∈ levelLocus S j) (hr : ParameterLands (direction (q : ℝ)) r)
    (hs : ParameterLands (direction (l : ℝ)) s) (hc : Connector r s B) : x ∉ B := by
  intro hb
  have hn := deep_no_landing (deep_of_levels h S hx)
  rcases hc with ⟨_,rfl⟩ | ⟨f,hf,_,h₀,h₁,hi,rfl⟩
  · exact hn q ((mem_singleton_iff.mp hb).symm ▸ hr)
  obtain ⟨t,rfl⟩ := hb
  have hr' : ¬ ∀ i, r ∈ levelLocus S i :=
    fun ht => deep_no_landing (deep_of_levels h S ht) q hr
  have hs' : ¬ ∀ i, s ∈ levelLocus S i :=
    fun ht => deep_no_landing (deep_of_levels h S ht) l hs
  obtain ⟨i,hi'⟩ := not_forall.mp hr'
  obtain ⟨j,hj'⟩ := not_forall.mp hs'
  let k := max i j
  let K := levelLocus S k
  have ha : f 0 ∉ K := by rw [h₀]; exact fun he => hi' (level_nesting h S (le_max_left i j) he)
  have hb : f 1 ∉ K := by rw [h₁]; exact fun he => hj' (level_nesting h S (le_max_right i j) he)
  have hk : IsClosed K := (return_locus_compact (S k).data.wake).1.isClosed
  have hu : univ ⊆ f ⁻¹' K := by
    refine closed_whole isPreconnected_univ (subset_univ _) (hk.preimage hf) ⟨t,hx k⟩ ?_
    intro z hz
    have hd := hi z (by rintro rfl; exact ha hz) (by rintro rfl; exact hb hz)
    have hg : f z ∈ interior K := by
      by_contra he
      have hw : f z ∈ frontier K := ⟨subset_closure hz,he⟩
      have ht : frontier K = K ∩ frontier mandelbrotSet := return_frontier (S k).data.wake
      exact (ht.subset hw).2.2 hd
    exact mem_nhdsWithin_of_mem_nhds (hf.continuousAt (mem_interior_iff_mem_nhds.mp hg))
  exact (ha (hu (mem_univ _))).elim

theorem avoids_lines (h : SatelliteChain p B' θ roots) (hx : ∀ j, x ∈ levelLocus S j)
    (hB : Line B) : x ∉ B := by
  obtain ⟨a,b,r,s,J,_,ha,hb,hj,rfl⟩ := hB
  have hm := ((return_locus_compact (S 0).data.wake).2.1 (hx 0)).1
  have hn := deep_no_landing (deep_of_levels h S hx)
  rintro ((hr | hs) | ht)
  · exact away_from_trace (direction_norm _) hm (fun he => hn a (he.symm ▸ ha)) hr
  · exact away_from_trace (direction_norm _) hm (fun he => hn b (he.symm ▸ hb)) hs
  exact avoid_connector h hx ha hb hj ht

/-- All points surviving the tower, whether or not copies shrink, are
inseparable by the full family of rational lines. -/
theorem tower_subset_fiber (h : SatelliteChain p B' θ roots) (hx : ∀ j, x ∈ levelLocus S j) :
    (⋂ j, levelLocus S j) ⊆ fiber x := by
  intro y hy
  have hm := ((return_locus_compact (S 0).data.wake).2.1 (mem_iInter.mp hy 0)).1
  have hc := (central_limit h S).2.1
  simp only [central_eq_level] at hc
  refine ⟨hm,?_⟩
  rintro ⟨B,hB,_,_,hn⟩
  exact hn (hc.isPreconnected.subset_connectedComponentIn (mem_iInter.mpr hx)
    (fun z hz => avoids_lines h (mem_iInter.mp hz) hB) hy)

/-- The same criterion covers a nondegenerate intersection. If
separation from the contact parameters holds cofinally in the shifted
planes, both definitions of the fiber give exactly the intersection. -/
theorem tower_fiber_criterion (h : SatelliteChain p B' θ roots)
    (hx : ∀ j, x ∈ levelLocus S j) :
    periodicFiber x = (⋂ j, levelLocus S j) ↔
      ∃ᶠ i in atTop, Disjoint (periodicFiber (levelMap S i x)) contactParameters := by
  have hm := ((return_locus_compact (S 0).data.wake).2.1 (hx 0)).1
  constructor
  · intro ht
    apply Eventually.frequently
    filter_upwards with i
    refine disjoint_left.mpr fun y hy hc => ?_
    let P := towerRoot S i
    have hw := (S i).data.wake
    let a : mandelbrotSet := ⟨levelMap S i x,StraightensTo.target (levelMap_spec (hx i)) hw⟩
    let b : mandelbrotSet := ⟨y,hy.1⟩
    have ha : (P.onM a:ℂ) = x := (P.onM_iff a x).mpr
      ((P.wake_action hw).mpr (levelMap_spec (hx i)))
    have hh : (P.onM b:ℂ) ∈ periodicFiber x := by
      rw [← ha]
      exact ⟨(P.onM b).2,mt (periodic_tuning P a b).mp hy.2⟩
    have hb := mem_iInter.mp (ht.subset hh)
    have he : levelMap S i (P.onM b) = y := (levelMap_iff (hb i)).mpr
      ((P.wake_action hw).mp (P.onM_spec b))
    exact deep_noncontact (tail_deep h hb i) (he.symm ▸ hc)
  intro he
  refine Subset.antisymm ?_ ((tower_subset_fiber h hx).trans (fiber_subset_periodic hm))
  by_contra hn
  obtain ⟨i,hi,z,hz,hk⟩ := (he.and_eventually (persistent_outside h hx hn)).exists
  let P := towerRoot S i
  have hw := (S i).data.wake
  let a : mandelbrotSet := ⟨levelMap S i x,StraightensTo.target (levelMap_spec (hx i)) hw⟩
  let b : mandelbrotSet := ⟨levelMap S i z,StraightensTo.target (levelMap_spec hk.1) hw⟩
  have ha : (P.onM a:ℂ) = x := (P.onM_iff a x).mpr
    ((P.wake_action hw).mpr (levelMap_spec (hx i)))
  have hb : (P.onM b:ℂ) = z := (P.onM_iff b z).mpr
    ((P.wake_action hw).mpr (levelMap_spec hk.1))
  refine disjoint_left.mp hi ⟨b.2,fun hh => hz.2 ?_⟩ hk.contact.1
  rw [← ha,← hb]
  exact (periodic_tuning P a b).mpr hh

theorem tower_fiber_eq (h : SatelliteChain p B' θ roots) (hx : ∀ j, x ∈ levelLocus S j)
    (ha : ∃ᶠ i in atTop, Disjoint (periodicFiber (levelMap S i x)) contactParameters) :
    fiber x = (⋂ j, levelLocus S j) := by
  have hm := ((return_locus_compact (S 0).data.wake).2.1 (hx 0)).1
  exact Subset.antisymm ((fiber_subset_periodic hm).trans
    ((tower_fiber_criterion h hx).mpr ha).subset) (tower_subset_fiber h hx)

theorem tower_periodic_criterion (h : SatelliteChain p B' θ roots)
    (hs : (⋂ j, levelLocus S j) = {x}) :
    periodicFiber x ⊆ {x} ↔
      ∃ᶠ i in atTop, Disjoint (periodicFiber (levelMap S i x)) contactParameters := by
  have hx : ∀ j, x ∈ levelLocus S j := mem_iInter.mp (hs.symm.subset (mem_singleton x))
  rw [← tower_fiber_criterion h hx,hs]
  exact ⟨fun ht => Subset.antisymm ht (singleton_subset_iff.mpr (mem_periodic
    ((return_locus_compact (S 0).data.wake).2.1 (hx 0)).1)),fun ht => ht.subset⟩

end LeanLibrary.Schleicher
