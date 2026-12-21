module

public import LeanLibrary.ComplexDynamics.Schleicher.VertexPeriod

/-! Cofinality of high marked copies at an arbitrary common point.
Neither compatibility of the markings nor satellite combinatorics
is assumed. -/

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
variable {t s A B'₀ l r' δ' : ℝ} {g : ℂ → ℂ}
open LeanLibrary.WindowPullback LeanLibrary.WindowFrontier LeanLibrary.ExternalApproximants
variable {j k : ℕ} {e f q : ℝ}

open LeanLibrary.ClosedRay LeanLibrary.SemicircleLift LeanLibrary.DoublingGaps
open LeanLibrary.CyclicOrder LeanLibrary.DistinctLandingDensity
open LeanLibrary.PeriodicSeparation

/-- If the postcritical orbit falls into a cycle before the return
period, the phase collision must occur at the marked vertex. -/
theorem short_cycle_vertex (hw : WakeData α β m w) (hc : c ∈ returnLocus α β m w)
    (hn : 0 < n) (hm : n < m+1) (hi : IsPeriodicPt (quadraticMap c) n ((quadraticMap c)^[i] c)) :
    c ∈ openWake α β w ∧ IsPeriodicPt (quadraticMap c) n (wakeMark α c) := by
  obtain ⟨_,hJ⟩ := seed_exists hw
  have he : c ≠ w := by
    rintro rfl
    exact hJ.no_root_visit hn hi ⟨i,rfl⟩
  obtain ⟨ho,_,U,_,_,G,_⟩ := ((return_locus_iff hw).mp hc).resolve_left he
  refine ⟨ho,?_⟩
  have hf := trapped_cycle G.piece
  have ht := (G.tests hw ho).1.mp hc
  let z := ((quadraticMap c)^[m+1])^[i] c
  have hmap : MapsTo ((quadraticMap c)^[m+1]) _ _ := image_subset_iff.mp hf.onto.subset
  have hz : z ∈ trapped c (m+1) U := hmap.iterate i ht
  have hp : IsPeriodicPt (quadraticMap c) n z := by
    unfold z
    rw [← iterate_mul,Nat.succ_mul,iterate_add_apply]
    exact hi.apply_iterate _
  have hx : z = wakeMark α c := hf.initial n hn hm ⟨hz,z,hz,hp.eq⟩
  rwa [← hx]

/-- At one fixed parameter, all sufficiently high copies through it
exclude every critical orbit eventually fixed by a prescribed iterate.
The time of entry into the cycle is unrestricted. -/
theorem high_excludes_cycle (hx : x ∈ mandelbrotSet) (hn : 0 < n) :
    ∃ N : ℕ, ∀ {α β : ℝ} {w : ℂ} {m : ℕ}, WakeData α β m w → N ≤ m →
      x ∈ returnLocus α β m w → x ≠ w → ∀ c ∈ returnLocus α β m w,
      ∀ i : ℕ, ¬ IsPeriodicPt (quadraticMap c) n ((quadraticMap c)^[i] c) := by
  obtain ⟨N,hN⟩ := vertex_access_bound hx hn
  refine ⟨max N n,?_⟩
  intro α β w m hw hm ht he c hc i hi
  obtain ⟨ho,_,_,_,_,G,_⟩ := ((return_locus_iff hw).mp ht).resolve_left he
  obtain ⟨hc',hf⟩ := short_cycle_vertex hw hc hn (by omega) hi
  have hp : IsPeriodicPt (quadraticMap x) n (wakeMark α x) := by
    rw [isPeriodicPt_iff_minimalPeriod_dvd,wake_exact_period hw ho hc']
    exact isPeriodicPt_iff_minimalPeriod_dvd.mp hf
  have hg := G.piece.gap
  obtain ⟨j,hj,hj',hu⟩ := hN _ hp hg.landing.orbit _ _ hg.landing.left
    (Nat.succ_pos m) (period_of_return hg.leftReturn).2
  exact hg.first j hj (by omega) ((angle_power _ _).trans hu)

theorem root_period_in_copy (h : Q.point ∈ P.locus) : P.time ≤ Q.time := by
  by_cases hp : P = cusp
  · rw [hp]
    exact Q.positive
  rw [P.locus_eq (frame hp).wake,← Root.prefix_iff hp] at h
  obtain ⟨R,rfl⟩ := h
  rw [tune_time]
  exact Nat.le_mul_of_pos_right _ R.positive

/-- All sufficiently high marked copies at x are contained in any
given marked copy there. This is a statement about the whole loci. -/
theorem high_copies_inside (hx : x ∈ P.locus) :
    ∃ N : ℕ, ∀ Q : Root, N ≤ Q.time → x ∈ Q.locus → x ≠ Q.point → Q.locus ⊆ P.locus := by
  by_cases hp : P = cusp
  · exact ⟨0,fun Q _ _ _ => by rw [hp,cusp_locus]; exact Q.locus_subset⟩
  let F := frame hp
  have hw := F.wake
  obtain ⟨N,hN⟩ := high_excludes_cycle (P.locus_subset hx) (Nat.succ_pos F.m)
  refine ⟨max N P.time+1,?_⟩
  intro Q hq hy hn
  have hQ : Q ≠ cusp := Root.nontrivial.mp (by have := P.positive; omega)
  let G := frame hQ
  have hg := G.wake
  have hl := G.length
  by_contra he
  rw [P.locus_eq hw] at hx he
  obtain ⟨z,hz,hz',hc⟩ := first_contact hw Q.locus_connected.isPreconnected Q.locus_compact
    Q.locus_subset hy hx he
  have hr : P.point ∉ Q.locus := fun ht =>
    (show P.time < Q.time by omega).not_ge (root_period_in_copy ht)
  have he' : z ≠ P.point := by rintro rfl; exact hr hz
  obtain ⟨j,hj⟩ := hc.resolve_left he'
  obtain ⟨_,_,_,_,_,M,_⟩ := ((return_locus_iff hw).mp hz').resolve_left he'
  rw [Q.locus_eq hg] at hy hz
  apply hN hg (by omega) hy hn z hz ((F.m+1)*(j+1))
  unfold returnSample at hj
  rw [iterate_mul,hj]
  exact (trapped_cycle M.piece).fixed

theorem deep_root (hx : DeepReturns x) (N : ℕ) :
    ∃ Q : Root, N < Q.time ∧ x ∈ Q.locus ∧ x ≠ Q.point := by
  obtain ⟨_,_,m,w,hw,hn,hi,he⟩ := deep_nonroot hx N
  let Q : Root := ⟨w,m+1,(root_portrait hw).1⟩
  exact ⟨Q,Nat.lt_succ_of_le hn,by rwa [Q.locus_eq hw],he⟩

theorem deep_member (hx : DeepReturns x) : x ∈ mandelbrotSet := by
  obtain ⟨Q,_,hQ,_⟩ := deep_root hx 0
  exact Q.locus_subset hQ

theorem deeper_factor (hx : DeepReturns x) (hp : x ∈ P.locus) (N : ℕ) :
    ∃ R : Root, N < R.time ∧ x ∈ (P.tune R).locus := by
  obtain ⟨k,hk⟩ := high_copies_inside hp
  obtain ⟨Q,hq,hy,hn⟩ := deep_root hx (max k (P.time*N))
  obtain ⟨R,rfl⟩ := (P.prefix_locus Q).mp (hk Q (by omega) hy hn)
  refine ⟨R,?_,hy⟩
  rw [tune_time] at hq
  exact lt_of_not_ge (fun he => (max_lt_iff.mp hq).2.not_ge (Nat.mul_le_mul_left _ he))

theorem deep_comparable (hx : DeepReturns x) (hp : x ∈ P.locus) (hq : x ∈ Q.locus) :
    P.locus ⊆ Q.locus ∨ Q.locus ⊆ P.locus := by
  obtain ⟨k,hk⟩ := high_copies_inside hp
  obtain ⟨l,hl⟩ := high_copies_inside hq
  obtain ⟨W,hw,hy,hn⟩ := deep_root hx (max k l)
  obtain ⟨Y,hY⟩ := (P.prefix_locus W).mp (hk W (by omega) hy hn)
  obtain ⟨Z,hZ⟩ := (Q.prefix_locus W).mp (hl W (by omega) hy hn)
  rw [Q.prefix_locus,P.prefix_locus]
  exact (Root.prefix_comparable (hY.trans hZ.symm)).symm

end LeanLibrary.Schleicher
