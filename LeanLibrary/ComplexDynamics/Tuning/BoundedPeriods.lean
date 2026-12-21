module

public import LeanLibrary.ComplexDynamics.Tuning.Cusp

/-! Compact straightening graphs at bounded target periods, including the seed root. -/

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

open LeanLibrary.RationalAttachments LeanLibrary.FiniteExceptions

theorem finite_components (n : ℕ) : {K | IsComponent n K}.Finite := by
  classical
  by_cases hn : 0 < n
  · let r : Set ℂ → ℂ := fun K => if h : IsComponent n K then (unique_root h).choose else 0
    have hr (K : Set ℂ) (h : IsComponent n K) : IsRoot n K (r K) := by
      unfold r
      rw [dite_eq_left h]
      exact (unique_root h).choose_spec.1
    have hf : r '' {K | IsComponent n K} ⊆ exceptionSet n := by
      rintro _ ⟨K,hK,rfl⟩
      exact ⟨n,K,dvd_refl _,hr K hK⟩
    refine ((finite_exceptions hn).subset hf).of_finite_image ?_
    intro A ha B hb he
    exact same_child ha hb (hr A ha).2.1.1 (he.symm ▸ (hr B hb).2.1.1)
  apply finite_empty.subset
  exact fun _ hk => (hn (positive hk)).elim

def componentGraph (α β : ℝ) (m : ℕ) (w : ℂ) (D : Set ℂ) :=
  {z : ℂ × ℂ | z.2 ∈ closure D ∧ StraightensTo α β m w z.1 z.2}

theorem Seed.compact_graph (h : Seed α β m w J) (hD : IsComponent n D) :
    IsCompact (componentGraph α β m w D) := by
  obtain ⟨r,hr,_⟩ := unique_root hD
  obtain ⟨T,_,_,ht⟩ := h.fiber_product hD hr.2.1.1
  let R := fiber α β m w r
  let f : R × closure D → ℂ × ℂ := fun z => ((T z : ℂ),(z.2 : ℂ))
  have he : componentGraph α β m w D = range f := by
    ext z
    constructor
    · rintro ⟨hd,hg⟩
      obtain ⟨⟨x,y⟩,hh⟩ := T.surjective ⟨z.1,z.2,hd,hg⟩
      have hh' : (T (x,y) : ℂ) = z.1 := congrArg Subtype.val hh
      exact ⟨(x,y),Prod.ext hh' ((ht x y _).mp (hh'.symm ▸ hg))⟩
    · rintro ⟨⟨x,y⟩,rfl⟩
      exact ⟨y.property,(ht x y _).mpr rfl⟩
  have : CompactSpace R := isCompact_iff_compactSpace.mp (h.parabolic_finite hr.2.2).isCompact
  have : CompactSpace (closure D) := by
    obtain ⟨g,hg⟩ := uniformization_closed hD
    apply isCompact_iff_compactSpace.mp
    rw [← (chart_image hg).2.1]
    exact (isCompact_closedBall _ _).image_of_continuousOn (chart_image hg).2.2
  rw [he]
  exact isCompact_range ((continuous_subtype_val.comp T.continuous).prodMk
    (continuous_subtype_val.comp continuous_snd))

def boundedGraph (α β : ℝ) (m : ℕ) (w : ℂ) (N : ℕ) :=
  ⋃ n ≤ N, ⋃ D ∈ {K | IsComponent n K}, componentGraph α β m w D

theorem Seed.bounded_graph_compact (h : Seed α β m w J) (N : ℕ) :
    IsCompact (boundedGraph α β m w N) :=
  (Set.finite_Iic N).isCompact_biUnion (fun n _ =>
    (finite_components n).isCompact_biUnion (fun _ hD => h.compact_graph hD))

theorem boundedGraph.spec {N : ℕ} (he : (c,d) ∈ boundedGraph α β m w N) :
    StraightensTo α β m w c d := by
  obtain ⟨_,_,hh⟩ := mem_iUnion₂.mp he
  obtain ⟨_,_,hh⟩ := mem_iUnion₂.mp hh
  exact hh.2

/-- At the root, the only possible obstruction to forward continuity
escapes every finite period bound, even allowing full boundaries. -/
theorem Seed.root_bounded (h : Seed α β m w J) (N : ℕ) (hV : V ∈ 𝓝 (1/4:ℂ)) :
    ∀ᶠ c in 𝓝 w, ∀ d, (c,d) ∈ boundedGraph α β m w N → d ∈ V := by
  let A := boundedGraph α β m w N ∩ Prod.snd ⁻¹' (interior V)ᶜ
  have ha : IsCompact A := (h.bounded_graph_compact N).inter_right
    (isOpen_interior.isClosed_compl.preimage continuous_snd)
  have hn : w ∉ Prod.fst '' A := by
    rintro ⟨⟨c,d⟩,⟨hg,hd⟩,he⟩
    exact hd (((boundedGraph.spec hg).cusp.mpr he).symm ▸ mem_interior_iff_mem_nhds.mpr hV)
  filter_upwards [(ha.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn] with c hc
  intro d hd
  apply interior_subset
  by_contra ht
  exact hc ⟨(c,d),⟨hd,ht⟩,rfl⟩

theorem Seed.inverse_bounded (h : Seed α β m w J) (N : ℕ)
    (ho : IsOpen U) (hu : fiber α β m w d ⊆ U) :
    ∀ᶠ z in 𝓝 d, ∀ c, (c,z) ∈ boundedGraph α β m w N → c ∈ U := by
  let A := boundedGraph α β m w N ∩ Prod.fst ⁻¹' Uᶜ
  have ha : IsCompact A := (h.bounded_graph_compact N).inter_right
    (ho.isClosed_compl.preimage continuous_fst)
  have hn : d ∉ Prod.snd '' A := by
    rintro ⟨⟨c,z⟩,⟨hg,hc⟩,he⟩
    obtain rfl : z = d := he
    exact hc (hu (boundedGraph.spec hg))
  filter_upwards [(ha.image continuous_snd).isClosed.isOpen_compl.mem_nhds hn] with z hz
  intro c hc
  by_contra ht
  exact hz ⟨(c,z),⟨hc,ht⟩,rfl⟩

/-- Over any hyperbolic interior target, even unrestricted nearby
targets have the same finite multiplicity, and the complete inverse
image varies by continuous sections. -/
theorem Seed.interior_sections (h : Seed α β m w J) (hD : IsComponent n D) (hd : d ∈ D) :
    (fiber α β m w d).Finite ∧ ∃ T : fiber α β m w d → ℂ → ℂ,
      (∀ x, ContinuousOn (T x) D ∧ T x d = x) ∧
      ∀ᶠ y in 𝓝 d, BijOn (fun x => T x y) univ (fiber α β m w y) := by
  classical
  obtain ⟨f,hf,hb⟩ := h.parallel_sections hD (subset_closure hd)
  let T := fun x z => if hz : z ∈ closure D then f x ⟨z,hz⟩ else 0
  have ht (x : fiber α β m w d) (y : closure D) : T x y = f x y := by simp [T]
  refine ⟨h.finite_fiber hD (subset_closure hd),T,fun x =>
    ⟨ContinuousOn.mono ?_ subset_closure,(ht x ⟨d,subset_closure hd⟩).trans (hf x).2.1⟩,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hf x).1.congr (fun y => (ht x y).symm)
  obtain ⟨g,hg⟩ := uniformization_closed hD
  filter_upwards [hg.inside.domain.mem_nhds hd] with y hy
  rw [show (fun x => T x y) = (fun x => f x ⟨y,subset_closure hy⟩) from
    funext fun x => ht x ⟨y,subset_closure hy⟩]
  exact hb _

end LeanLibrary.Tuning
