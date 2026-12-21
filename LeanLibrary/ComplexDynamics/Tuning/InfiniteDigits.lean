module

public import LeanLibrary.ComplexDynamics.Tuning.CanonicalAccess

/-! Infinite binary addresses and their exact realization by marked angular returns. -/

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
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.CharacteristicPair
open LeanLibrary.ParabolicWake LeanLibrary.PeriodicParameterLanding LeanLibrary.ParameterRays
open LeanLibrary.ClosedComponents LeanLibrary.PrimitiveParameter
variable {A : ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

theorem bit_injective (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : ∀ i, circleBit (squareIter i u) = circleBit (squareIter i v)) : u = v := by
  obtain ⟨s,hs,rfl⟩ := normalized_direction hu
  obtain ⟨t,ht,rfl⟩ := normalized_direction hv
  suffices s = t by rw [this]
  by_contra hn
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / dist s t) (show (1:ℝ) < 2 by norm_num)
  exact (binary_precision (k := k) hs ht fun i _ => he i).not_ge
    ((div_lt_iff₀' (by positivity)).mpr ((div_lt_iff₀ (dist_pos.mpr hn)).mp hk)).le

theorem infinite_word (hw : WakeData α β m w) (s : ℕ → Bool) :
    ∃! u, u ∈ angularCantor α β m ∧
      ∀ i, readDigit α β m (squareIter ((m+1)*i) u) = s i := by
  let C (k : ℕ) := angularCantor α β m ∩
    ⋂ i < k, (squareIter ((m+1)*i)) ⁻¹' digitArc α β m (s i)
  have hk (k : ℕ) : IsCompact (C k) := by
    refine (cantor_compact α β m).inter_right (isClosed_iInter fun i =>
      isClosed_iInter fun _ => IsClosed.preimage (by unfold squareIter; fun_prop) ?_)
    have hd : Continuous direction := by unfold LeanLibrary.DynamicalRays.direction; fun_prop
    cases s i
    · rw [left_digit]; exact (isCompact_Icc.image hd).isClosed
    rw [right_digit]; exact (isCompact_Icc.image hd).isClosed
  have hh (k : ℕ) : (C k).Nonempty := by
    obtain ⟨u,⟨hu,he⟩,_⟩ := word_realized hw (Nat.succ_pos k) (fun i => s i)
    refine ⟨u,hu.2,mem_iInter₂.mpr fun i hi => ?_⟩
    have hh := orbit_read hw hu ⟨i,hi.trans (Nat.lt_succ_self k)⟩
    rw [iter_squareIter,he] at hh
    exact hh
  have hd (k : ℕ) : C (k+1) ⊆ C k := fun _ hz => ⟨hz.1,mem_iInter₂.mpr fun _ hi =>
    mem_iInter₂.mp hz.2 _ (hi.trans (Nat.lt_succ_self k))⟩
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hd hh (hk 0) (fun k => (hk k).isClosed)
  have ha := (mem_iInter.mp hu 0).1
  have he (i : ℕ) := read_digit hw (show squareIter ((m+1)*i) u ∈ digitArc α β m (s i)
    from mem_iInter₂.mp (mem_iInter.mp hu (i+1)).2 i (Nat.lt_succ_self i))
  refine ⟨u,⟨ha,he⟩,?_⟩
  rintro v ⟨hv,hv'⟩
  apply angular_unique hw hv ha
  intro k
  funext i
  simp only [digits,iter_squareIter,hv',he]

end LeanLibrary.Tuning
