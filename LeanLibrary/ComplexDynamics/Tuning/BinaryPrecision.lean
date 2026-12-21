module

public import LeanLibrary.ComplexDynamics.Tuning.ComponentUnion

/-! Dyadic error bounds for the marked target angle in the reciprocal coordinate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.DynamicalRays LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open LeanLibrary.WindowPullback LeanLibrary.ExteriorSector LeanLibrary.InnerDirections

open LeanLibrary.ExternalUniformization LeanLibrary.ExternalApproximants LeanLibrary.ExteriorCollar
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalSeries LeanLibrary.CanonicalRays
open LeanLibrary.ExteriorLogarithm LeanLibrary.QuadraticRigidity LeanLibrary.FiniteClusterLimit
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.ParabolicTails
open LeanLibrary.ParabolicLanding LeanLibrary.FixedPointAccess LeanLibrary.RayAccumulation
open LeanLibrary.MovingRayTurn LeanLibrary.FullPrimaryPortrait LeanLibrary.JuliaExpansion
open LeanLibrary.CompactAccess LeanLibrary.ClosedRay LeanLibrary.RationalLanding
open LeanLibrary.ParabolicRoots LeanLibrary.ParabolicAccessPeriod LeanLibrary.HyperbolicComponents
open LeanLibrary.EdgeFibers LeanLibrary.FourRayTips LeanLibrary.FourRayReturn
open LeanLibrary.MilnorGeometry LeanLibrary.TrappedReturn LeanLibrary.MarkedStraightening
open LeanLibrary.PhaseCoincidence LeanLibrary.MovingReturnBoundary LeanLibrary.ReturnLocus
open LeanLibrary.RoomSeparation LeanLibrary.NeutralChords
open LeanLibrary.RayOrder LeanLibrary.RayReciprocity LeanLibrary.SectorCoordinates
open LeanLibrary.MinimumArc LeanLibrary.DistinctLandingDensity
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.CharacteristicPair
open LeanLibrary.ParabolicWake LeanLibrary.PeriodicParameterLanding LeanLibrary.ParameterRays
open LeanLibrary.ClosedComponents LeanLibrary.PrimitiveParameter
variable {A : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

/-- Choose the terminating expansion at dyadic directions. -/
def circleBit (z : ℂ) : Bool := if z = -1 then true else targetBit z

theorem bit_value {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) :
    circleBit (direction s) = decide (1/2 ≤ s) := by
  have h0 : direction 0 = 1 := by simp [direction]
  have h1 : direction (1/2) = -1 := by simpa only [zero_add,h0] using half_turn 0
  have hl := hs.2
  rcases hs.1.eq_or_lt with rfl|hs'
  · classical
    norm_num [circleBit,h0,targetBit,cyclicSum,angularGap,Real.pi_pos.ne]
  rcases lt_trichotomy s (1/2) with ht|ht|ht
  · have hh := ordered_sum hs' ht (by norm_num)
    rw [h0,h1] at hh
    have hn : direction s ≠ -1 := by
      intro he
      rw [he] at hh
      have hh' := reversed_sum 1 (-1) (-1)
      linarith [Real.pi_pos]
    classical
    simp [circleBit,hn,targetBit,hh,show -Real.pi ≠ Real.pi by linarith [Real.pi_pos]]
    linarith
  · rw [ht,h1]; simp [circleBit]
  · have hh := ordered_sum (by norm_num : (0:ℝ) < 1/2) ht (by linarith)
    rw [h0,h1] at hh
    have hh' : cyclicSum 1 (direction s) (-1) = Real.pi := by rw [reversed_sum,hh,neg_neg]
    classical
    simp [circleBit,targetBit,hh']
    linarith

theorem normalized_direction (hu : ‖u‖ = 1) : ∃ t ∈ Ico (0:ℝ) 1, direction t = u := by
  obtain ⟨s,rfl⟩ := lift_unit hu
  simpa only [zero_add] using lift_angle s 0

theorem binary_step {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (he : circleBit (direction s) = circleBit (direction t)) :
    ∃ a ∈ Ico (0:ℝ) 1, ∃ b ∈ Ico (0:ℝ) 1, direction a = (direction s)^2 ∧
      direction b = (direction t)^2 ∧ a-b = 2*(s-t) := by
  rw [bit_value hs,bit_value ht,decide_eq_decide] at he
  by_cases hn : 1/2 ≤ s
  · have hh := he.mp hn
    have hh' (x : ℝ) : direction (2*x-1) = (direction x)^2 := by
      simpa only [Int.cast_neg,Int.cast_one,← sub_eq_add_neg,angle_double] using
        direction_periodic (2*x) (-1)
    exact ⟨2*s-1,⟨by linarith,by linarith [hs.2]⟩,2*t-1,⟨by linarith,by linarith [ht.2]⟩,
      hh' _,hh' _,by ring⟩
  have hh := mt he.mpr hn
  exact ⟨2*s,⟨by linarith [hs.1],by linarith⟩,2*t,⟨by linarith [ht.1],by linarith⟩,
    angle_double _,angle_double _,by ring⟩

theorem binary_precision {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (hb : ∀ i < k, circleBit (squareIter i (direction s)) = circleBit (squareIter i (direction t))) :
    dist s t < 1 / 2^k := by
  induction k generalizing s t with
  | zero =>
    rw [Real.dist_eq,pow_zero,div_one,abs_lt]
    constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
  | succ k ih =>
    obtain ⟨a,ha,b,hb',ha',hb'',he⟩ := binary_step hs ht
      (by simpa [squareIter] using hb 0 (Nat.succ_pos k))
    have hh := ih ha hb' (by
      intro i hi
      have h := hb (1+i) (by omega)
      rw [square_comp 1 i,square_comp 1 i] at h
      rw [ha',hb'']
      simpa [squareIter] using h)
    rw [Real.dist_eq,he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
    rw [Real.dist_eq,pow_succ,← div_div]
    linarith

end LeanLibrary.Tuning
