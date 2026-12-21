module

public import LeanLibrary.ComplexDynamics.Tuning.FullContinuity

/-! Compactness of the full graph and simultaneous tuning on all closed components. -/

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

open LeanLibrary.HyperbolicLanding LeanLibrary.BoundaryExtension

open LeanLibrary.PeriodicPointAccess LeanLibrary.AnalyticLanding LeanLibrary.RayPersistence
open LeanLibrary.CardioidPortrait LeanLibrary.DividingFixedPoint LeanLibrary.ParabolicRayPeriod
open LeanLibrary.BlockRotation LeanLibrary.RayReturn LeanLibrary.ReturnMembership
open LeanLibrary.ExternalPotential LeanLibrary.ReturnFilledSet LeanLibrary.ClosedReturnMap
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimaryRayPeriod


open LeanLibrary.PeriodicLanding LeanLibrary.RationalLanding
variable {p q : ℕ} {ε : ℝ}

open LeanLibrary.ExternalInfinity LeanLibrary.InvertedExterior LeanLibrary.ExteriorRiemannMap
open LeanLibrary.RadialAccess LeanLibrary.CircularCuts LeanLibrary.DiskRadical
open LeanLibrary.ExternalCoordinate LeanLibrary.ExternalPotential
open scoped ComplexOrder
open LeanLibrary.FixedPairUniqueness

/-- The whole graph is compact, including the pair (w, 1/4). -/
theorem full_graph_compact (hw : WakeData α β m w) :
    IsCompact {p : ℂ × ℂ | StraightensTo α β m w p.1 p.2} := by
  let f (z : returnLocus α β m w) := ((z:ℂ),(parameter hw z:ℂ))
  have hc : Continuous f :=
    continuous_subtype_val.prodMk (continuous_subtype_val.comp (continuous_straightening hw))
  have : CompactSpace (returnLocus α β m w) :=
    isCompact_iff_compactSpace.mp (return_locus_compact hw).1
  have he : range f = {p : ℂ × ℂ | StraightensTo α β m w p.1 p.2} := by
    ext p
    constructor
    · rintro ⟨z,rfl⟩
      exact parameter_spec hw z
    intro hp
    have hh : StraightensTo α β m w p.1 p.2 := hp
    exact ⟨⟨_,hh.source hw⟩,Prod.ext rfl ((parameter_iff hw _).mpr hh)⟩
  rw [← he]
  exact isCompact_range hc

theorem limit_straightening {ι : Type} {l : Filter ι} [l.NeBot] {C Y : ι → ℂ}
    (hw : WakeData α β m w) (hc : Tendsto C l (𝓝 c)) (hy : Tendsto Y l (𝓝 d))
    (he : ∀ᶠ i in l, StraightensTo α β m w (C i) (Y i)) :
    StraightensTo α β m w c d :=
  (full_graph_compact hw).isClosed.mem_of_tendsto (hc.prodMk_nhds hy) he

theorem fiber_control (hw : WakeData α β m w)
    (ho : IsOpen U) (hi : fiber α β m w d ⊆ U) :
    ∀ᶠ z in 𝓝 d, fiber α β m w z ⊆ U := by
  have hk := ((full_graph_compact hw).inter_right
    (ho.isClosed_compl.preimage continuous_fst)).image continuous_snd
  have hd : d ∉ Prod.snd '' ({p : ℂ × ℂ | StraightensTo α β m w p.1 p.2} ∩
      Prod.fst ⁻¹' Uᶜ) := by
    rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    exact hb (hi ha)
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hd] with z hz a ha
  by_contra hn
  exact hz ⟨(a,z),⟨ha,hn⟩,rfl⟩

theorem unique_fiber_limit {ι : Type} {l : Filter ι} {C Y : ι → ℂ}
    (hw : WakeData α β m w) (he : ∀ᶠ i in l, StraightensTo α β m w (C i) (Y i))
    (hy : Tendsto Y l (𝓝 d)) (hu : fiber α β m w d = {c}) : Tendsto C l (𝓝 c) := by
  intro U hU
  have hi : fiber α β m w d ⊆ interior U := by
    rw [hu,singleton_subset_iff]
    exact mem_interior_iff_mem_nhds.mpr hU
  exact ((hy.eventually (fiber_control hw isOpen_interior hi)).and he).mono
    fun _ h => interior_subset (h.1 h.2)

/-- The target set need not be compact, closed, or forward invariant.
Continuity of the inverse follows from compactness of the entire graph. -/
theorem singleton_tuning (hw : WakeData α β m w) (S : Set ℂ)
    (hu : ∀ d ∈ S, ∃! c, StraightensTo α β m w c d) :
    ∃ T : S ≃ₜ overSet α β m w S,
      ∀ d, ∀ c : ℂ, (T d : ℂ) = c ↔ StraightensTo α β m w c d := by
  obtain ⟨T,ht⟩ := singleton_equiv hw S hu
  have hf (d : S) : StraightensTo α β m w (T d) d := (ht d _).mp rfl
  have hg (z : overSet α β m w S) : StraightensTo α β m w z (T.symm z) :=
    (ht _ _).mp (congrArg Subtype.val (T.apply_symm_apply z))
  refine ⟨⟨T,?_,?_⟩,ht⟩
  · rw [continuous_iff_continuousAt]
    intro d
    refine tendsto_subtype_rng.mpr (unique_fiber_limit hw (.of_forall hf)
      (continuous_subtype_val.tendsto d) ?_)
    exact Set.eq_singleton_iff_unique_mem.mpr ⟨hf d,fun _ h => ((ht d _).mpr h).symm⟩
  · let e : overSet α β m w S → returnLocus α β m w :=
      fun z => ⟨z,(hg z).source hw⟩
    have he : Continuous e := continuous_subtype_val.subtype_mk _
    rw [continuous_iff_continuousAt]
    intro z
    apply tendsto_subtype_rng.mpr
    have hh := (continuous_subtype_val.comp ((continuous_straightening hw).comp he)).tendsto z
    change Tendsto (fun x => (parameter hw (e x):ℂ)) _ (𝓝 (parameter hw (e z):ℂ)) at hh
    rw [(parameter_iff hw _).mpr (hg z)] at hh
    exact hh.congr fun x => (parameter_iff hw _).mpr (hg x)

/-- Simultaneous homeomorphism for the union of individual component
closures, including sequences of unbounded periods. -/
theorem component_union_homeomorphism (hw : WakeData α β m w) :
    ∃ T : componentUnion ≃ₜ overSet α β m w componentUnion,
      ∀ d, ∀ c : ℂ, (T d : ℂ) = c ↔ StraightensTo α β m w c d :=
  singleton_tuning hw _ (fun _ hd => union_unique hw hd)

/-- Existence extends to the closure of the union. Uniqueness there
is a separate issue. -/
theorem lift_component_limit (hw : WakeData α β m w) (hd : d ∈ closure componentUnion) :
    ∃ c ∈ closure (overSet α β m w componentUnion), StraightensTo α β m w c d := by
  let S := closure (overSet α β m w componentUnion)
  have hk := ((full_graph_compact hw).inter_right
    ((show IsClosed S from isClosed_closure).preimage continuous_fst)).image continuous_snd
  have hi : componentUnion ⊆ Prod.snd '' ({p : ℂ × ℂ | StraightensTo α β m w p.1 p.2} ∩
      Prod.fst ⁻¹' S) := by
    intro z hz
    obtain ⟨a,ha,_⟩ := union_unique hw hz
    exact ⟨(a,z),⟨ha,subset_closure ⟨z,hz,ha⟩⟩,rfl⟩
  obtain ⟨⟨c,z⟩,⟨hc,hs⟩,rfl⟩ := closure_minimal hi hk.isClosed hd
  exact ⟨c,hs,hc⟩

end LeanLibrary.Tuning
