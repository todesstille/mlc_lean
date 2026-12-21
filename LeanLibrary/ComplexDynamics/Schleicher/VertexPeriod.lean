module

public import LeanLibrary.ComplexDynamics.Schleicher.DyadicCut

/-! The ray period at a noncritical periodic vertex is independent
of the periodic access. The lift moves with the dynamical point. -/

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

private theorem moving_wrap (hu : RayEnd c g u x) (hv : RayEnd c g v x)
    (hu' : RayEnd c g (u^2) y) (hv' : RayEnd c g (v^2) y) (hx : x ≠ 0) (hy : y ≠ 0) :
    offset (angularLift g y) (u^2) (v^2) =
      wrapAngle (2*(angularLift g x v-angularLift g x u)) := by
  have hn := mul_ne_zero (show (2:ℂ) ≠ 0 from two_ne_zero) hx
  have hn' := mul_ne_zero (show (2:ℂ) ≠ 0 from two_ne_zero) hy
  have ha := norm_ne_zero_iff.mp (by rw [hu.unit]; exact one_ne_zero : ‖u‖ ≠ 0)
  have hb := norm_ne_zero_iff.mp (by rw [hv.unit]; exact one_ne_zero : ‖v‖ ≠ 0)
  have he : Complex.exp (logTip g y (v^2)-logTip g y (u^2)) = (2*x)*v^2/((2*x)*u^2) := by
    rw [Complex.exp_sub,lift_exp hv' hy,lift_exp hu' hy,mul_div_mul_left _ _ hn',
      mul_div_mul_left _ _ hn]
  obtain ⟨k,hk⟩ := doubling_relation hn ha hb (lift_exp hv hx) (lift_exp hu hx) he
  apply wrapped_equal
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [lifted_semicircle hv hu hx]
  · linarith [lifted_semicircle hv' hu' hy,Real.pi_pos]
  exact ⟨k,by rw [Complex.sub_im] at hk; exact hk⟩

private theorem moving_order (hc : c ∈ mandelbrotSet) (hn : AvoidsZero c x)
    (hu : RayEnd c g u x) (hv : RayEnd c g v x) (hw : RayEnd c g w x)
    (hl : offset (angularLift g x) u v < offset (angularLift g x) u w) (i : ℕ) :
    offset (angularLift g ((quadraticMap c)^[i] x)) (squareIter i u) (squareIter i v) <
    offset (angularLift g ((quadraticMap c)^[i] x)) (squareIter i u) (squareIter i w) := by
  induction i with
  | zero => simpa [squareIter] using hl
  | succ i ih =>
    have hu' := ray_after hu hc (i+1)
    have hv' := ray_after hv hc (i+1)
    have hw' := ray_after hw hc (i+1)
    rw [square_succ] at hu' hv' hw'
    have h₁ := ray_after hu hc i
    have h₂ := ray_after hv hc i
    have h₃ := ray_after hw hc i
    rw [square_succ,square_succ,square_succ,
      moving_wrap h₁ h₂ hu' hv' (hn i) (hn _),moving_wrap h₁ h₃ hu' hw' (hn i) (hn _)]
    apply wrap_order (lifted_semicircle h₂ h₁ (hn i)) (lifted_semicircle h₃ h₁ (hn i)) _ ih
    rw [sub_sub_sub_cancel_right]
    exact lifted_semicircle h₂ h₃ (hn i)

/-- Two periodic rays at the same noncritical periodic vertex have
the same least period, including the case of several cycles of rays. -/
theorem periodic_access_return (hc : c ∈ mandelbrotSet) (hn : AvoidsZero c x)
    (hu : RayEnd c (seriesAt c) u x) (hv : RayEnd c (seriesAt c) v x)
    (he : squareIter n u = u) (hm : 0 < m) (hf : squareIter m v = v) :
    squareIter n v = v := by
  have hp := periodic_end hc hu.unit he hu.landing
  have hv' := ray_after hv hc n
  rw [hp.eq] at hv'
  let A := angularLift (seriesAt c) x
  let f (j : ℕ) := offset A u (squareIter (n*j) v)
  have heq : f 0 = f m := by
    have hh := (periodic_multiple (show periodicDirection m v from ⟨hv.unit,hf⟩)
      (dvd_mul_left m n)).2
    unfold f
    rw [hh]
    simp [squareIter]
  have hi (j : ℕ) : squareIter (n*j) u = u :=
    (periodic_multiple (show periodicDirection n u from ⟨hu.unit,he⟩) (dvd_mul_right n j)).2
  rcases lt_trichotomy (offset A u v) (offset A u (squareIter n v)) with h|h|h
  · have hh : StrictMono f := by
      apply strictMono_nat_of_lt_succ
      intro j
      have hh := moving_order hc hn hu hv hv' h (n*j)
      rw [(hp.mul_const j).eq,hi j,← square_comp,Nat.add_comm n,← Nat.mul_succ] at hh
      exact hh
    exact ((hh hm).ne heq).elim
  · have hh := wrap_inj (lifted_semicircle hv hu (hn 0))
      (lifted_semicircle hv' hu (hn 0)) h
    exact argument_injective (mul_ne_zero two_ne_zero (show x ≠ 0 from hn 0)) hv'.unit hv.unit
      (lift_exp hv' (hn 0)) (lift_exp hv (hn 0)) (sub_left_inj.mp hh.symm)
  · have hh : StrictAnti f := by
      apply strictAnti_nat_of_succ_lt
      intro j
      have hh := moving_order hc hn hu hv' hv h (n*j)
      rw [(hp.mul_const j).eq,hi j,← square_comp,Nat.add_comm n,← Nat.mul_succ] at hh
      exact hh
    exact ((hh hm).ne heq.symm).elim

theorem periodic_vertices (c : ℂ) (hn : 0 < n) :
    {z | IsPeriodicPt (quadraticMap c) n z}.Finite := by
  have rep (j : ℕ) : ∃ P : Polynomial ℂ, ∀ z, P.eval z = (quadraticMap c)^[j] z := by
    induction j with
    | zero => exact ⟨Polynomial.X,fun z => by simp⟩
    | succ j ih =>
      obtain ⟨P,hP⟩ := ih
      exact ⟨P^2 + Polynomial.C c,fun z => by
        rw [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_C,hP,iterate_succ_apply']; rfl⟩
  obtain ⟨P,hP⟩ := rep n
  have hn' : P - Polynomial.X ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at hP
    let z : ℂ := ↑(3+‖c‖ : ℝ)
    have hz : IsPeriodicPt (quadraticMap c) n z := by
      change (quadraticMap c)^[n] z = z
      rw [← hP,Polynomial.eval_X]
    have hb := periodic_size hn hz
    rw [show ‖z‖ = 3+‖c‖ by unfold z; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 3+‖c‖)]] at hb
    linarith
  apply (Polynomial.finite_setOfPred_isRoot hn').subset
  intro z hz
  change (P - Polynomial.X).eval z = 0
  rw [Polynomial.eval_sub,Polynomial.eval_X,hP]
  exact sub_eq_zero.mpr hz

theorem vertex_access_bound (hc : c ∈ mandelbrotSet) (hn : 0 < n) :
    ∃ N : ℕ, ∀ z, IsPeriodicPt (quadraticMap c) n z → AvoidsZero c z →
      ∀ m : ℕ, ∀ u, RayEnd c (seriesAt c) u z → 0 < m → squareIter m u = u →
      ∃ j, 0 < j ∧ j ≤ N ∧ squareIter j u = u := by
  classical
  have step (z : ℂ) : ∃ N : ℕ, AvoidsZero c z →
      ∀ m : ℕ, ∀ u, RayEnd c (seriesAt c) u z → 0 < m → squareIter m u = u →
      ∃ j, 0 < j ∧ j ≤ N ∧ squareIter j u = u := by
    by_cases h : ∃ j, 0 < j ∧ ∃ v, RayEnd c (seriesAt c) v z ∧ squareIter j v = v
    · obtain ⟨j,hj,v,hv,he⟩ := h
      exact ⟨j,fun hz m u hu hm hf =>
        ⟨j,hj,le_rfl,periodic_access_return hc hz hv hu he hm hf⟩⟩
    exact ⟨0,fun _ m u hu hm hf => (h ⟨m,hm,u,hu,hf⟩).elim⟩
  choose N hN using step
  obtain ⟨b,hb⟩ := ((periodic_vertices c hn).image N).bddAbove
  refine ⟨b,fun z hz h m u hu hm hf => ?_⟩
  obtain ⟨j,hj,hl,he⟩ := hN z h m u hu hm hf
  exact ⟨j,hj,hl.trans (hb (mem_image_of_mem N hz)),he⟩

end LeanLibrary.Schleicher
