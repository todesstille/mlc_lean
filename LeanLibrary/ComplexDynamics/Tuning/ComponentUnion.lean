module

public import LeanLibrary.ComplexDynamics.Tuning.AllComponents

/-! The common tuning map on all closed components and the topology of bounded-period unions. -/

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

/-- The union of the individual closures. No closure of the union
and no density assertion are involved. -/
def componentUnion := {d : ℂ | ∃ n D, IsComponent n D ∧ d ∈ closure D}

def componentsThrough (N : ℕ) :=
  {d : ℂ | ∃ n ≤ N, ∃ D, IsComponent n D ∧ d ∈ closure D}

theorem union_unique (hw : WakeData α β m w) (hd : d ∈ componentUnion) :
    ∃! c, StraightensTo α β m w c d := by
  obtain ⟨_,_,hD,hd⟩ := hd
  exact component_unique hw hD hd

/-- Uniqueness on the target set gives a simultaneous inverse there. -/
theorem singleton_equiv (hw : WakeData α β m w) (B : Set ℂ)
    (hu : ∀ d ∈ B, ∃! c, StraightensTo α β m w c d) :
    ∃ T : B ≃ overSet α β m w B,
      ∀ d, ∀ c : ℂ, (T d : ℂ) = c ↔ StraightensTo α β m w c d := by
  let S := overSet α β m w B
  have he (d : B) := hu d d.property
  let T : B → S := fun d =>
    ⟨(he d).choose,d,d.property,(he d).choose_spec.1⟩
  have ht (d : B) (c : ℂ) : (T d : ℂ) = c ↔ StraightensTo α β m w c d :=
    ⟨fun h => h ▸ (show StraightensTo α β m w (T d) d from (he d).choose_spec.1),
      fun h => (he d).unique (he d).choose_spec.1 h⟩
  have hi : Bijective T := by
    constructor
    · intro a b hab
      exact Subtype.ext (((ht a _).mp (congrArg Subtype.val hab)).unique hw ((ht b _).mp rfl))
    rintro ⟨c,d,hd,hc⟩
    exact ⟨⟨d,hd⟩,Subtype.ext ((ht ⟨d,hd⟩ c).mpr hc)⟩
  exact ⟨Equiv.ofBijective T hi,ht⟩

theorem union_tuning (hw : WakeData α β m w) :
    ∃ T : componentUnion ≃ overSet α β m w componentUnion,
      ∀ d, ∀ c : ℂ, (T d : ℂ) = c ↔ StraightensTo α β m w c d :=
  singleton_equiv hw _ (fun _ hd => union_unique hw hd)

theorem bounded_component_tuning (hw : WakeData α β m w) (N : ℕ) :
    ∃ T : componentsThrough N ≃ₜ overSet α β m w (componentsThrough N),
      ∀ d, ∀ c : ℂ, (T d : ℂ) = c ↔ StraightensTo α β m w c d := by
  obtain ⟨J,h⟩ := seed_exists hw
  refine compact_graph_tuning hw _ ?_ ?_
  · have hg : {z : ℂ × ℂ | z.2 ∈ componentsThrough N ∧ StraightensTo α β m w z.1 z.2}
        = boundedGraph α β m w N := by
      ext z
      constructor
      · rintro ⟨⟨n,hn,D,hD,hd⟩,he⟩
        exact mem_iUnion₂.mpr ⟨n,hn,mem_iUnion₂.mpr ⟨D,hD,hd,he⟩⟩
      intro hz
      obtain ⟨n,hn,hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨D,hD,hd,he⟩ := mem_iUnion₂.mp hz
      exact ⟨⟨n,hn,D,hD,hd⟩,he⟩
    rw [hg]
    exact h.bounded_graph_compact N
  · rintro ⟨d,_,_,_,hD,hd⟩
    exact component_unique hw hD hd

end LeanLibrary.Tuning
