module

public import LeanLibrary.ComplexDynamics.Tuning.PrimeCenters

/-! Propagation from any closed component with a single simple fiber. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.SatelliteTower LeanLibrary.MilnorUniformization LeanLibrary.RationalAttachments
open LeanLibrary.RationalSatelliteChains

variable {c d w : ℂ} {m n i j : ℕ} {α β : ℝ} {D J K : Set ℂ} {g : ℂ → ℂ}

theorem Seed.lift_from_one (h : Seed α β m w J) (hD : IsComponent n D) (hd : d ∈ closure D)
    (hu : ∃! c, StraightensTo α β m w c d) :
    ∃! K, ExactLift α β m w n K D := by
  obtain ⟨c,hc,_⟩ := hu
  obtain ⟨K,hK,hx,hi⟩ := h.lift_through hD hd hc
  refine ⟨K,⟨hK,hD,?_⟩,?_⟩
  · intro F g hF hg t ht a
    have hm := h.match_component (positive hD) hK hi hD hx hd hc hF hg ht
    have hv := (chart_image hg).2.1.subset (mem_image_of_mem _ ht)
    have he := fiber_one_iff.mp ((h.same_count hD hv hd).trans
      (fiber_one_iff.mpr ⟨c,hc,by assumption⟩))
    exact ⟨fun ha => he.unique ha hm, fun ha => ha.symm ▸ hm⟩
  intro L hl
  exact same_child hl.source hK (hl.preimage.subset ⟨d,hd,hc⟩) hx

variable {p q : ℕ → ℕ} {B A : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots r₀ : ℕ → ℂ}

theorem chain_start_any (hD : IsComponent n D) (ht : ∀ i, 1 < (θ i).den) :
    ∃ q A r, SatelliteChain q A θ r ∧ q 0 = n ∧ A 0 = D := by
  let q := fun i => n * chainPeriod θ i
  have he : q 0 = n := mul_one _
  have hs : IsHypComponent (q 0) D := he.symm ▸ (component_iff (locus_eq _)).mpr hD
  have hp (i : ℕ) : q (i+1) = q i * (θ i).den := (Nat.mul_assoc _ _ _).symm
  have hh (i : ℕ) : 0 < q i := Nat.mul_pos (positive hD) (chain_positive θ i)
  obtain ⟨A,r,hA,hr⟩ := choose_steps hs hp (fun i _ h => rational_step (hh i) (ht i) h)
  exact ⟨q,A,r,⟨hh 0,hA.symm ▸ hs,ht,hp,hr⟩,he,hA⟩

theorem ExactLift.branches (ht : ExactLift α β m w n K D) (h : Seed α β m w J)
    (hs : SatelliteChain p B θ roots) (hs0 : p 0 = (m+1)*n) (hsK : B 0 = K)
    (hu : SatelliteChain q A θ r₀) (hu0 : q 0 = n) (huD : A 0 = D) (j : ℕ) :
    p j = (m+1)*q j ∧ ExactLift α β m w (q j) (B j) (A j) := by
  induction j with
  | zero =>
    rw [hs0,hsK,hu0,huD]
    exact ⟨rfl,ht⟩
  | succ j ih =>
    rw [hs.periods,hu.periods,ih.1,Nat.mul_assoc]
    have hv := hs.attaches j
    rw [ih.1] at hv
    exact ⟨rfl,ih.2.child h (hs.large j) hv (hu.attaches j)⟩

theorem ExactLift.tree_fiber (ht : ExactLift α β m w n K D) (h : Seed α β m w J)
    (hd : d ∈ satelliteTree n D) : ∃! c, StraightensTo α β m w c d := by
  obtain ⟨q,A,θ,r,g,hq,hA,hd⟩ := hd
  obtain ⟨p,B,s,hB,hp,hK⟩ := chain_start_any ht.source g.large
  obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hd
  exact (ht.branches h hB hp hK g hq hA j).2.unique hj

theorem ExactLift.tree_preimage (ht : ExactLift α β m w n K D) (h : Seed α β m w J) :
    overSet α β m w (satelliteTree n D) = satelliteTree ((m+1)*n) K := by
  ext c
  constructor
  · rintro ⟨d,⟨q,A,θ,r,g,hq,hA,hd⟩,he⟩
    obtain ⟨p,B,s,hB,hp,hK⟩ := chain_start_any ht.source g.large
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hd
    have hu := (ht.branches h hB hp hK g hq hA j).2
    exact ⟨_,_,_,_,hB,hp,hK,mem_iUnion₂.mpr ⟨j,hj,hu.preimage.subset ⟨d,hx,he⟩⟩⟩
  · rintro ⟨p,B,θ,r,g,hp,hB,hc⟩
    obtain ⟨q,A,s,hA,hq,hD⟩ := chain_start_any ht.target g.large
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hc
    have hu := (ht.branches h g hp hB hA hq hD j).2
    obtain ⟨d,hd,he⟩ := hu.preimage.symm.subset hx
    exact ⟨d,⟨_,_,_,_,hA,hq,hD,mem_iUnion₂.mpr ⟨j,hj,hd⟩⟩,he⟩

theorem Seed.small_lift (h : Seed α β m w J) (hD : IsComponent n D) (hn : n ≤ 3) :
    ∃! K, ExactLift α β m w n K D := by
  obtain ⟨d,hd,_⟩ := center_exists hD
  exact h.lift_from_one hD (subset_closure hd) (h.through_three hD hn (subset_closure hd))

theorem Seed.small_tree (h : Seed α β m w J) (hD : IsComponent n D) (hn : n ≤ 3)
    (hd : d ∈ satelliteTree n D) : ∃! c, StraightensTo α β m w c d :=
  (h.small_lift hD hn).choose_spec.1.tree_fiber h hd

end LeanLibrary.Tuning
