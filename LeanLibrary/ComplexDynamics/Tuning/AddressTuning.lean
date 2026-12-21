module

public import LeanLibrary.ComplexDynamics.Tuning.AddressSeparation

/-! The inverse on a countable union of closed components is continuous. -/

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

open LeanLibrary.TowerCriticalVisits LeanLibrary.RationalAttachments
open LeanLibrary.CanonicalRays LeanLibrary.HyperbolicBoundary
open LeanLibrary.ClosedComponents

variable {p : ℕ → ℕ} {B : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots : ℕ → ℂ}
  {i j : ℕ} {S : ∀ i, LevelSector p B θ roots i}

/-- Compactness of the ambient closure suffices when the fibers above
the image of the original set are singletons even in that closure. -/
theorem homeomorph_of_closed_fibers (hk : IsCompact (closure J))
    (hf : ContinuousOn f (closure J)) (he : f '' J = D)
    (hu : ∀ c ∈ J, ∀ d ∈ closure J, f c = f d → c = d) :
    ∃ T : J ≃ₜ D, ∀ c, (T c : ℂ) = f c := by
  have hb : BijOn f J D := ⟨image_subset_iff.mp he.subset,
    fun x hx y hy => hu x hx y (subset_closure hy),he.symm.subset⟩
  let e := hb.equiv f
  have hc : Continuous e :=
    (hf.mono subset_closure).domRestrict.subtype_mk (fun x => hb.mapsTo x.property)
  have he' (x : J) : (e x : ℂ) = f x := rfl
  have hm : IsClosedMap e := by
    intro A hA
    obtain ⟨U,hU,rfl⟩ := (isClosed_induced_iff (f := (Subtype.val : J → ℂ))).mp hA
    have hs := (hk.inter_right hU).image_of_continuousOn (hf.mono inter_subset_left)
    have hset : e '' (Subtype.val ⁻¹' U) =
        (Subtype.val : D → ℂ) ⁻¹' (f '' (closure J ∩ U)) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,⟨subset_closure x.property,hx⟩,rfl⟩
      · rintro ⟨z,⟨hz,hU⟩,he⟩
        obtain ⟨x,rfl⟩ := e.surjective y
        have hx := hu x x.property z hz ((he' x).symm.trans he.symm)
        exact ⟨x,show (x : ℂ) ∈ U from hx.symm ▸ hU,rfl⟩
    rw [hset]
    exact hs.isClosed.preimage continuous_subtype_val
  exact ⟨e.toHomeomorphOfContinuousClosed hc hm,he'⟩

/-- A homeomorphism on the entire union, with its plane subspace
topology. This includes the first root, every joint root and every
neutral parameter of the chosen components. -/
theorem address_tuning (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) :
    ∃ T : chainFrom (imageChain S i) 0 ≃ₜ chainFrom B (i+1),
      ∀ c, ∀ d : ℂ, (T.symm c : ℂ) = d ↔ LevelGraph S i c d := by
  obtain ⟨e,he⟩ := homeomorph_of_closed_fibers (chain_compact h S i) (chain_map h S le_rfl)
    (tail_image h S i 0) fun _ hc _ hd => tail_fiber h S hc hd
  refine ⟨e.symm,fun c d => ?_⟩
  change (e c : ℂ) = d ↔ _
  rw [he,levelMap_iff (chain_capture h S i (subset_closure c.property))]

/-- Tuning on the closures, interpreted as a relation until injectivity
on the accumulation set is known. -/
def Prefix (S : ∀ i, LevelSector p B θ roots i) (i : ℕ) (d c : ℂ) : Prop :=
  c ∈ closure (chainFrom B (i+1)) ∧ LevelGraph S i c d

theorem prefix_iff (h : SatelliteChain p B θ roots) :
    Prefix S i d c ↔ c ∈ closure (chainFrom B (i+1)) ∧ levelMap S i c = d :=
  and_congr_right fun hc => (levelMap_iff (chain_capture h S i hc)).symm

theorem prefix_exists (h : SatelliteChain p B θ roots) :
    (∃ c, Prefix S i d c) ↔ d ∈ closure (chainFrom (imageChain S i) 0) := by
  rw [← closed_tail_image h S]
  exact exists_congr fun _ => prefix_iff h

/-- Even allowing all accumulation points as candidates, the inverse
is single-valued at every point of the union of closed components. -/
theorem prefix_unique (h : SatelliteChain p B θ roots)
    (hd : d ∈ chainFrom (imageChain S i) 0) : ∃! c, Prefix S i d c := by
  rw [← tail_image h S] at hd
  obtain ⟨x,hx,rfl⟩ := hd
  refine ⟨x,(prefix_iff h).mpr ⟨subset_closure hx,rfl⟩,?_⟩
  intro c hc
  obtain ⟨hy,he⟩ := (prefix_iff h).mp hc
  exact (tail_fiber h S hx hy he.symm).symm

/-- Composition in the tuning direction. For the reverse inclusion
one must also recover membership in the deeper source tail. -/
theorem prefix_composition (h : SatelliteChain p B θ roots)
    (S : ∀ i, LevelSector p B θ roots i) (T : ShiftSectors S i) (k : ℕ) (c d : ℂ) :
    Prefix S (i+k+1) d c ↔ ∃ b, Prefix T k d b ∧ Prefix S i b c := by
  have hs := shifted_chain h S i
  constructor
  · intro hc
    obtain ⟨hx,he⟩ := (prefix_iff h).mp hc
    refine ⟨levelMap S i c,(prefix_iff hs).mpr ⟨?_,(successive_closed h S T k hx).trans he⟩,
      (prefix_iff h).mpr ⟨closure_mono (chain_anti B (by omega)) hx,rfl⟩⟩
    rw [← closed_tail_image h S]
    exact mem_image_of_mem _ hx
  · rintro ⟨b,hb,hc⟩
    obtain ⟨hx,rfl⟩ := (prefix_iff h).mp hc
    obtain ⟨hy,he⟩ := (prefix_iff hs).mp hb
    have hz : c ∈ closure (chainFrom B (i+k+1+1)) := by
      rw [closure_chain] at hx
      rcases hx with hx | hx
      · rw [← closed_tail_image h S] at hy
        obtain ⟨z,hz,he⟩ := hy
        have hc := tail_fiber h S hx (closure_mono (chain_anti B (by omega)) hz) he.symm
        exact hc.symm ▸ hz
      exact mem_iInter.mp hx _
    exact (prefix_iff h).mpr ⟨hz,(successive_closed h S T k hz).symm.trans he⟩

/-- For an address whose components have at most one accumulation
point, the homeomorphism extends over the whole closure. It suffices
more generally to distinguish points of the original limit set. -/
theorem closed_address_tuning (h : SatelliteChain p B θ roots)
    (hi : InjOn (levelMap S i) (addressLimit B)) :
    ∃ T : closure (chainFrom (imageChain S i) 0) ≃ₜ closure (chainFrom B (i+1)),
      ∀ c, ∀ d : ℂ, (T.symm c : ℂ) = d ↔ LevelGraph S i c d := by
  let A := closure (chainFrom B (i+1))
  have hu : InjOn (levelMap S i) A := by
    intro x hx y hy he
    rcases (closure_chain B (i+1)).subset hx with hx' | hx'
    · exact tail_fiber h S hx' hy he
    rcases (closure_chain B (i+1)).subset hy with hy' | hy'
    · exact (tail_fiber h S hy' hx he.symm).symm
    exact hi hx' hy' he
  have ha : closure A = A := closure_closure
  have hk : IsCompact (closure A) := ha.symm ▸ (show IsCompact A from chain_compact h S i)
  have hc : ContinuousOn (levelMap S i) (closure A) := by rw [ha]; exact chain_map h S le_rfl
  obtain ⟨e,he⟩ := homeomorph_of_closed_fibers hk hc (closed_tail_image h S i 0)
    fun _ hx _ hy => hu hx (ha.subset hy)
  refine ⟨e.symm,fun c d => ?_⟩
  change (e c : ℂ) = d ↔ _
  rw [he,levelMap_iff (chain_capture h S i c.property)]

end LeanLibrary.Tuning
