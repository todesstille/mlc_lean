module

public import LeanLibrary.ComplexDynamics.Tuning.BoundedPeriods

/-! Homeomorphisms on the finite subtrees and the obstruction at unbounded periods. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open LeanLibrary.MarkedStraightening LeanLibrary.PhaseCoincidence
open LeanLibrary.ClosedComponents LeanLibrary.HyperbolicBoundary

/-- All closed components of the main satellite tree up to a period
bound. Every branch is allowed. -/
def boundedTree (N : ℕ) :=
  ⋃ n ≤ N, ⋃ D ∈ {K | IsComponent n K ∧ closure K ⊆ satelliteTree 1 mainCardioid}, closure D

theorem boundedTree_subset (N : ℕ) : boundedTree N ⊆ satelliteTree 1 mainCardioid := by
  intro d hd
  obtain ⟨_,_,hd⟩ := mem_iUnion₂.mp hd
  obtain ⟨_,hD,hd⟩ := mem_iUnion₂.mp hd
  exact hD.2 hd

theorem boundedTree_compact (N : ℕ) : IsCompact (boundedTree N) := by
  refine (Set.finite_Iic N).isCompact_biUnion (fun n _ =>
    ((finite_components n).subset (show {K | IsComponent n K ∧
      closure K ⊆ satelliteTree 1 mainCardioid} ⊆ _ from fun _ hh => hh.1)).isCompact_biUnion ?_)
  intro D hD
  obtain ⟨g,hg⟩ := uniformization_closed hD.1
  rw [← (chart_image hg).2.1]
  exact (isCompact_closedBall _ _).image_of_continuousOn (chart_image hg).2.2

theorem boundedTree_exhaustion :
    (⋃ N, boundedTree N) = satelliteTree 1 mainCardioid := by
  refine Subset.antisymm (iUnion_subset boundedTree_subset) ?_
  rintro d ⟨p,B,a,r,h,hp,hB,hd⟩
  obtain ⟨j,hj,hc⟩ := mem_iUnion₂.mp hd
  have hs : closure (B j) ⊆ satelliteTree 1 mainCardioid := fun _ hz =>
    ⟨_,_,_,_,h,hp,hB,mem_iUnion₂.mpr ⟨j,hj,hz⟩⟩
  exact mem_iUnion.mpr ⟨p j,mem_iUnion₂.mpr ⟨p j,le_rfl,mem_iUnion₂.mpr
    ⟨B j,⟨chain_component h j,hs⟩,hc⟩⟩⟩

theorem boundedTree_graph {N : ℕ} (hd : d ∈ boundedTree N) (he : StraightensTo α β m w c d) :
    (c,d) ∈ boundedGraph α β m w N := by
  obtain ⟨n,hn,hu⟩ := mem_iUnion₂.mp hd
  obtain ⟨D,hD,hx⟩ := mem_iUnion₂.mp hu
  exact mem_iUnion₂.mpr ⟨n,hn,mem_iUnion₂.mpr ⟨D,hD.1,hx,he⟩⟩

/-- The projections of a compact graph with singleton fibers give
a homeomorphism for the subspace topologies on both sides. -/
theorem compact_graph_tuning (hw : WakeData α β m w) (S : Set ℂ)
    (hk : IsCompact {z : ℂ × ℂ | z.2 ∈ S ∧ StraightensTo α β m w z.1 z.2})
    (hu : ∀ d : S, ∃! c, StraightensTo α β m w c d) :
    ∃ T : S ≃ₜ overSet α β m w S,
      ∀ d, ∀ c : ℂ, (T d : ℂ) = c ↔ StraightensTo α β m w c d := by
  let G := {z : ℂ × ℂ | z.2 ∈ S ∧ StraightensTo α β m w z.1 z.2}
  have : CompactSpace G := isCompact_iff_compactSpace.mp hk
  let p : G → S := fun z => ⟨z.val.2,z.property.1⟩
  let q : G → overSet α β m w S := fun z => ⟨z.val.1,_,z.property⟩
  have hp : Bijective p := by
    constructor
    · intro a b he
      have hh := a.property.2
      have ht : a.val.2 = b.val.2 := congrArg Subtype.val he
      rw [ht] at hh
      exact Subtype.ext (Prod.ext ((hu (p b)).unique hh b.property.2) ht)
    intro d
    obtain ⟨c,hc,_⟩ := hu d
    exact ⟨⟨(c,d),d.property,hc⟩,rfl⟩
  have hq : Bijective q := by
    constructor
    · intro a b he
      have hh := a.property.2
      have ht : a.val.1 = b.val.1 := congrArg Subtype.val he
      rw [ht] at hh
      exact Subtype.ext (Prod.ext ht (hh.unique hw b.property.2))
    rintro ⟨c,d,hd,he⟩
    exact ⟨⟨(c,d),hd,he⟩,rfl⟩
  have hc : Continuous (Equiv.ofBijective p hp) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hd : Continuous (Equiv.ofBijective q hq) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let P := hc.homeoOfEquivCompactToT2
  let Q := hd.homeoOfEquivCompactToT2
  refine ⟨P.symm.trans Q,?_⟩
  intro d c
  obtain ⟨z,rfl⟩ := P.surjective d
  change (Q (P.symm (P z)) : ℂ) = c ↔ _
  rw [P.symm_apply_apply]
  exact ⟨fun he => (show z.val.1 = c from he) ▸ z.property.2,
    fun he => (hu (P z)).unique z.property.2 he⟩

/-- Both projections are homeomorphisms. The source side includes
every preimage in the return locus, with the plane topology. -/
theorem Seed.bounded_tree_tuning (h : Seed α β m w J) (N : ℕ) :
    ∃ T : boundedTree N ≃ₜ overSet α β m w (boundedTree N),
      ∀ d, ∀ c : ℂ, (T d : ℂ) = c ↔ StraightensTo α β m w c d := by
  let G := {z : ℂ × ℂ | z.2 ∈ boundedTree N ∧ StraightensTo α β m w z.1 z.2}
  have hk : IsCompact G := by
    have hg : G = boundedGraph α β m w N ∩ Prod.snd ⁻¹' boundedTree N :=
      Set.ext fun z => ⟨fun hz => ⟨boundedTree_graph hz.1 hz.2,hz.1⟩,
        fun hz => ⟨hz.2,boundedGraph.spec hz.1⟩⟩
    rw [hg]
    exact (h.bounded_graph_compact N).inter_right
      ((boundedTree_compact N).isClosed.preimage continuous_snd)
  exact compact_graph_tuning h.wake _ hk (fun d => h.tree_fiber (boundedTree_subset N d.property))

/-- Any limit at the seed root different from the cusp must escape
all bounded-period closed components. Periods here refer to target
components. This conclusion requires no satellite assumption on them. -/
theorem Seed.escape_periods {ι : Type} {l : Filter ι} {C Y : ι → ℂ}
    (h : Seed α β m w J) (he : ∀ᶠ i in l, StraightensTo α β m w (C i) (Y i))
    (hc : Tendsto C l (𝓝 w)) (hd : Tendsto Y l (𝓝 d)) (hn : d ≠ 1/4) (N : ℕ) :
    ∀ᶠ i in l, ∀ n ≤ N, ∀ D, IsComponent n D → Y i ∉ closure D := by
  obtain ⟨U,V,hu,hv,ht⟩ := t2_separation hn
  filter_upwards [he,hc.eventually (h.root_bounded N (hv.mem_nhds ht.2.1)),
    hd.eventually (hu.mem_nhds ht.1)] with i hi h1 h2
  intro n hn D hD hy
  exact disjoint_left.mp ht.2.2 h2
    (h1 (Y i) (mem_iUnion₂.mpr ⟨n,hn,mem_iUnion₂.mpr ⟨D,hD,hy,hi⟩⟩))

theorem Seed.cluster_not_hyperbolic {ι : Type} {l : Filter ι} [l.NeBot] {C Y : ι → ℂ}
    (h : Seed α β m w J) (he : ∀ᶠ i in l, StraightensTo α β m w (C i) (Y i))
    (hc : Tendsto C l (𝓝 w)) (hd : Tendsto Y l (𝓝 d)) (n : ℕ) : d ∉ locus n := by
  intro hl
  have hn : d ≠ 1/4 := fun hx => (neutral_boundary one_pos norm_one cusp_label).2
    (hx ▸ locus_interior n hl)
  have hD : IsComponent n (region n d) := ⟨_,hl,rfl⟩
  obtain ⟨g,hg⟩ := uniformization_closed hD
  obtain ⟨i,hi,hy⟩ := ((h.escape_periods he hc hd hn n).and
    (hd.eventually (hg.inside.domain.mem_nhds (mem_connectedComponentIn hl)))).exists
  exact hi n le_rfl _ hD (subset_closure hy)

end LeanLibrary.Tuning
