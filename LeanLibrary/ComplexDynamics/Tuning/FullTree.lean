module

public import LeanLibrary.ComplexDynamics.Tuning.ExactLift

/-! The unrestricted preimage of the satellite tree, also for primitive seeds. -/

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

open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains

variable {p q : ℕ → ℕ} {B A : ℕ → Set ℂ} {θ : ℕ → ℚ} {roots r₀ : ℕ → ℂ}

theorem Seed.pair_addresses (h : Seed α β m w J)
    (hs : SatelliteChain p B θ roots) (hs0 : p 0 = m+1) (hsJ : B 0 = J)
    (ht : SatelliteChain q A θ r₀) (ht0 : q 0 = 1) (htM : A 0 = mainCardioid) (j : ℕ) :
    p j = (m+1)*q j ∧ ExactLift α β m w (q j) (B j) (A j) := by
  induction j with
  | zero =>
    rw [hs0,hsJ,ht0,htM,mul_one]
    exact ⟨rfl,h.cardioid⟩
  | succ j ih =>
    rw [hs.periods,ht.periods,ih.1,Nat.mul_assoc]
    have hu := hs.attaches j
    rw [ih.1] at hu
    exact ⟨rfl,ih.2.child h (hs.large j) hu (ht.attaches j)⟩

theorem Seed.source_chain (h : Seed α β m w J) (ht : SatelliteChain q A θ r₀) (hq : q 0 = 1) :
    ∃ B roots, B 0 = J ∧ SatelliteChain (fun k => (m+1)*q k) B θ roots := by
  let p := fun k => (m+1)*q k
  have hp : p 0 = m+1 := by simp [p,hq]
  have hc : IsHypComponent (p 0) J := hp.symm ▸ (component_iff (locus_eq _)).mpr h.root.1
  have he (k : ℕ) : p (k+1) = p k * (θ k).den := by simp only [p,ht.periods k,Nat.mul_assoc]
  have hu (k : ℕ) := Nat.mul_pos (Nat.succ_pos m) (all_positive ht k)
  obtain ⟨B,r,hB,hr⟩ := choose_steps hc he (fun k _ hh => rational_step (hu k) (ht.large k) hh)
  exact ⟨B,r,hB,hu 0,hB.symm ▸ hc,ht.large,he,hr⟩

/-- All candidate parameters are in the quantifier. In particular
there are no extra preimages outside the chosen satellite tree. -/
theorem Seed.tree_fiber (h : Seed α β m w J) (hd : d ∈ satelliteTree 1 mainCardioid) :
    ∃! c, StraightensTo α β m w c d := by
  obtain ⟨q,A,a,r,g,hq,hA,hd⟩ := hd
  obtain ⟨B,s,hB,hs⟩ := h.source_chain g hq
  obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hd
  exact (h.pair_addresses hs (by simp [hq]) hB g hq hA j).2.unique hj

theorem Seed.tree_preimage (h : Seed α β m w J) :
    {c | ∃ d ∈ satelliteTree 1 mainCardioid, StraightensTo α β m w c d} =
      satelliteTree (m+1) J := by
  ext c
  constructor
  · rintro ⟨d,⟨q,A,a,r,g,hq,hA,hd⟩,he⟩
    obtain ⟨B,s,hB,hs⟩ := h.source_chain g hq
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hd
    have hu := (h.pair_addresses hs (by simp [hq]) hB g hq hA j).2
    exact ⟨_,_,_,_,hs,by simp [hq],hB,mem_iUnion₂.mpr ⟨j,hj,hu.preimage.subset ⟨d,hx,he⟩⟩⟩
  · rintro ⟨p,B,a,r,g,hp,hB,hc⟩
    obtain ⟨⟨A,s⟩,⟨hA,hs⟩,_⟩ := chain_from_main g.large
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hc
    have hu := (h.pair_addresses g hp hB hs rfl hA j).2
    obtain ⟨d,hd,he⟩ := hu.preimage.symm.subset hx
    exact ⟨d,⟨_,_,_,_,hs,rfl,hA,mem_iUnion₂.mpr ⟨j,hj,hd⟩⟩,he⟩

/-- Tuning on the finite satellite tree for any marked seed with a
captured central component. The graph uses the actual straightening
on the entire return locus of the seed. -/
theorem Seed.tree_bijection (h : Seed α β m w J) :
    ∃ T : satelliteTree 1 mainCardioid ≃ satelliteTree (m+1) J,
      ∀ d, ∀ c : ℂ, (T d : ℂ) = c ↔ StraightensTo α β m w c d := by
  let A := satelliteTree 1 mainCardioid
  let B := satelliteTree (m+1) J
  have he (d : A) : ∃ c : B, StraightensTo α β m w c d := by
    obtain ⟨c,hc,_⟩ := h.tree_fiber d.property
    exact ⟨⟨c,h.tree_preimage.subset ⟨d,d.property,hc⟩⟩,hc⟩
  choose T hT using he
  have hi : Injective T := by
    intro d e ht
    have hu := hT d
    rw [ht] at hu
    exact Subtype.ext (hu.unique h.wake (hT e))
  have hs : Surjective T := by
    intro c
    obtain ⟨d,hd,hc⟩ := h.tree_preimage.symm.subset c.property
    exact ⟨⟨d,hd⟩,Subtype.ext ((h.tree_fiber hd).unique (hT ⟨d,hd⟩) hc)⟩
  exact ⟨Equiv.ofBijective T ⟨hi,hs⟩,fun d c =>
    ⟨fun he => (show (T d : ℂ) = c from he) ▸ hT d,fun hc =>
      (h.tree_fiber d.property).unique (hT d) hc⟩⟩

end LeanLibrary.Tuning
