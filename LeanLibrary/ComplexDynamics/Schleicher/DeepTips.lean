module

public import LeanLibrary.ComplexDynamics.Schleicher.Tails

/-! A rational parameter tip cannot belong to arbitrarily deep copies. -/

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

theorem deep_nonparabolic (hx : DeepReturns x) (Q : Root) : x ≠ Q.point := by
  intro he
  subst x
  obtain ⟨a,b,m,r,hw,hm,hq,_⟩ := deep_nonroot hx Q.time
  let P : Root := ⟨r,m+1,(root_portrait hw).1⟩
  have hp : P ≠ cusp := (Root.nontrivial (P := P)).mp (wake_long hw)
  have he : Q.point ∈ P.locus := by rwa [P.locus_eq hw]
  rw [P.locus_eq (frame hp).wake,← Root.prefix_iff hp] at he
  obtain ⟨R,hr⟩ := he
  have hh : m+1 ≤ Q.time := by
    rw [← hr,tune_time]
    exact Nat.le_mul_of_pos_right _ (parabolic_positive R.parabolic)
  omega

/-- At the last occurrence of a rational parameter tip before the
periodic tail, continuation gives a dynamical critical relation. -/
theorem deep_no_landing (hx : DeepReturns x) (q : ℚ) :
    ¬ ParameterLands (direction q) x := by
  classical
  let u := direction q
  have hu : ‖u‖ = 1 := direction_norm _
  obtain ⟨i,n,hn,he⟩ := direction_repeats
    (rational_order q (rational_multiple q) (direction_integer q.num))
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have hp : 0 < p := by omega
  have hr : squareIter (i+p) u = squareIter i u := he.symm
  intro hl
  have hc := tip_member hu hl
  let D (j : ℕ) := ParameterLands (squareIter j u) x
  have bound (j : ℕ) (hj : D j) : j ≤ i := by
    by_contra! hji
    obtain ⟨k,_,_,hg,_⟩ := (landing_parabolic hp (late_period hu hr hji.le) hj).2.2
    exact deep_nonparabolic hx ⟨x,k,hg.2.2⟩ rfl
  have h₀ : D 0 := by simpa [D,squareIter,u] using hl
  let j := Nat.findGreatest D i
  have hj : D j := Nat.findGreatest_spec (P := D) (bound 0 h₀) h₀
  have ht := after (cuts hu hp hr) (j+1)
  have hf : x ∈ CompleteRays.freeParameters (angles (squareIter (j+1) u)) := by
    apply (free_inside ht hc).mpr
    rintro ⟨_,⟨k,rfl⟩,hk⟩
    change ParameterLands (squareIter k (squareIter (j+1) u)) x at hk
    rw [← square_comp] at hk
    have hh : j+1+k ≤ j := Nat.le_findGreatest (P := D) (bound _ hk) hk
    omega
  have hv : ‖squareIter j u‖ = 1 := by simp [squareIter,hu]
  have h' := forward_cluster ht hv (by rw [← square_succ]; exact first _) (lands_cluster hj) hf
  rw [← square_succ] at h'
  have hg : squareIter (i+p) (squareIter (j+1) u) = squareIter i (squareIter (j+1) u) := by
    rw [← square_comp,← square_comp,Nat.add_comm (j+1),Nat.add_comm (j+1),
      square_comp (i+p),hr,square_comp i (j+1)]
  have hh := critical_relation hc (ht.system.1 _ (first _)) h' hg
  rw [← iterate_succ_apply,← iterate_succ_apply] at hh
  have := critical_injective hx hh
  omega

end LeanLibrary.Schleicher
