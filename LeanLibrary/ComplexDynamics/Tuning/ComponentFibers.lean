module

public import LeanLibrary.ComplexDynamics.Tuning.ParabolicLift

/-! A finite product description of the entire inverse image of a closed hyperbolic component. -/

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

open LeanLibrary.RationalAttachments

/-- Use any fiber as the index set, even one over a contact of
components. Each section runs over one closed component of the
product period. -/
theorem Seed.parallel_sections (h : Seed α β m w J)
    (hD : IsComponent n D) (hd : d ∈ closure D) :
    ∃ T : fiber α β m w d → closure D → ℂ,
      (∀ x, Continuous (T x) ∧ T x ⟨d,hd⟩ = x ∧
        ∃ K, IsComponent ((m+1)*n) K ∧ range (T x) = closure K) ∧
      ∀ y, BijOn (fun x => T x y) univ (fiber α β m w y) := by
  let R := fiber α β m w d
  have hs (x : R) : ∃ K, IsComponent ((m+1)*n) K ∧ (x:ℂ) ∈ closure K ∧
      ∃ T : closure D ≃ₜ closure K, ∀ z, StraightensTo α β m w (T z) z := by
    obtain ⟨K,hK,hx,hi⟩ := h.lift_through hD hd x.property
    exact ⟨K,hK,hx,h.component_section hK hi hD hx hd x.property⟩
  choose K hk hx T hT using hs
  refine ⟨fun x z => T x z,fun x => ⟨continuous_subtype_val.comp (T x).continuous,
    h.section_unique (hT x) (hx x) ⟨d,hd⟩ x.property,K x,hk x,?_⟩,?_⟩
  · exact Subset.antisymm (range_subset_iff.mpr fun y => (T x y).property) fun z hz => by
      obtain ⟨y,he⟩ := (T x).surjective ⟨z,hz⟩
      exact ⟨y,congrArg Subtype.val he⟩
  intro y
  refine ⟨fun x _ => hT x y,?_,?_⟩
  · intro x _ u _ he
    have hu : (T x y : ℂ) ∈ closure (K u) :=
      (show (T x y : ℂ) = T u y from he).symm ▸ (T u y).property
    have heq := same_child (hk x) (hk u) (T x y).property hu
    exact Subtype.ext ((h.section_unique (hT x) (hx x) ⟨d,hd⟩ x.property).symm.trans
      (h.section_unique (hT x) (heq.symm ▸ hx u) ⟨d,hd⟩ u.property))
  intro c hc
  obtain ⟨A,hA,hc',hi⟩ := h.lift_through hD y.property hc
  obtain ⟨U,hU⟩ := h.component_section hA hi hD hc' y.property hc
  let x : R := ⟨_,hU ⟨d,hd⟩⟩
  have he := same_child (hk x) hA (hx x) (U ⟨d,hd⟩).property
  exact ⟨x,mem_univ _,h.section_unique (hT x) (he.symm ▸ hc') y hc⟩

theorem Seed.finite_fiber (h : Seed α β m w J) (hD : IsComponent n D) (hd : d ∈ closure D) :
    (fiber α β m w d).Finite := by
  obtain ⟨r,hr,_⟩ := unique_root hD
  obtain ⟨T,_,ht⟩ := h.parallel_sections hD hr.2.1.1
  have : Finite (fiber α β m w r) := (h.parabolic_finite hr.2.2).to_subtype
  exact (finite_univ.image _).subset (ht ⟨d,hd⟩).surjOn

theorem Seed.fiber_product (h : Seed α β m w J)
    (hD : IsComponent n D) (hd : d ∈ closure D) :
    ∃ T : (fiber α β m w d × closure D) ≃ₜ overSet α β m w (closure D),
      (∀ x, (T (x,⟨d,hd⟩) : ℂ) = x) ∧
      (∀ x, ∃ K, IsComponent ((m+1)*n) K ∧ range (fun y => (T (x,y) : ℂ)) = closure K) ∧
      (∀ x y z, StraightensTo α β m w (T (x,y)) z ↔ (y : ℂ) = z) := by
  let R := fiber α β m w d
  let A := overSet α β m w (closure D)
  obtain ⟨T,ht,hb⟩ := h.parallel_sections hD hd
  have he (x : R) (y : closure D) : StraightensTo α β m w (T x y) y :=
    (hb y).mapsTo (mem_univ x)
  let e : (R × closure D) → A := fun u => ⟨T u.1 u.2,_,u.2.property,he u.1 u.2⟩
  have hi : Injective e := by
    rintro ⟨x,y⟩ ⟨u,v⟩ hh
    have hu : T x y = T u v := congrArg Subtype.val hh
    have hx := he x y
    rw [hu] at hx
    obtain rfl : y = v := Subtype.ext (hx.unique h.wake (he u v))
    exact Prod.ext ((hb y).injOn (mem_univ _) (mem_univ _) hu) rfl
  have hs : Surjective e := by
    rintro ⟨c,y,hy,hc⟩
    obtain ⟨x,_,hx⟩ := (hb ⟨y,hy⟩).surjOn hc
    exact ⟨(x,⟨y,hy⟩),Subtype.ext hx⟩
  have hf := h.finite_fiber hD hd
  have : DiscreteTopology R := isDiscrete_iff_discreteTopology.mp hf.isDiscrete
  have : CompactSpace R := isCompact_iff_compactSpace.mp hf.isCompact
  have : CompactSpace (closure D) := by
    apply isCompact_iff_compactSpace.mp
    obtain ⟨g,hg⟩ := uniformization_closed hD
    rw [← (chart_image hg).2.1]
    exact (isCompact_closedBall _ _).image_of_continuousOn (chart_image hg).2.2
  have hc : Continuous (Equiv.ofBijective e ⟨hi,hs⟩) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact continuousAt_prod_of_discrete_left.mpr (((ht u.1).1.subtype_mk
      (fun y => show T u.1 y ∈ A from ⟨_,y.property,he _ _⟩)).continuousAt)
  exact ⟨hc.homeoOfEquivCompactToT2,fun x => (ht x).2.1,fun x => (ht x).2.2,
    fun x y _ => ⟨fun hz => (he x y).unique h.wake hz,fun hz => hz ▸ he x y⟩⟩

end LeanLibrary.Tuning
