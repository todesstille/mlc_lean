module

public import LeanLibrary.ComplexDynamics.Tuning.CriticalFibers

/-! Control near the cusp in the inverse direction without restrictions on the approach. -/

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

/-- Escape from a prescribed neighborhood of a fiber can occur only
towards the adjoined root. -/
theorem inverse_control (hw : WakeData α β m w) (ho : IsOpen U) (hu : w ∈ U)
    (hi : fiber α β m w d ⊆ U) : ∀ᶠ z in 𝓝 d, fiber α β m w z ⊆ U := by
  let A := returnLocus α β m w \ U
  have ha : IsCompact A := (return_locus_compact hw).1.diff ho
  let e : A → returnLocus α β m w := inclusion Set.sdiff_subset
  let f : A → ℂ := fun z => parameter hw (e z)
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hn : (e z : ℂ) ≠ w := fun hz => z.property.2 ((show (z:ℂ) = w from hz).symm ▸ hu)
    exact continuous_subtype_val.continuousAt.comp ((continuous_off_root hw _ hn).comp he.continuousAt)
  have : CompactSpace A := isCompact_iff_compactSpace.mp ha
  have hd : d ∉ range f := by
    rintro ⟨z,rfl⟩
    exact z.property.2 (hi (parameter_spec hw (e z)))
  filter_upwards [(isCompact_range hf).isClosed.isOpen_compl.mem_nhds hd] with z hz
  intro c hc
  by_contra hn
  let a : A := ⟨c,StraightensTo.source hc hw,hn⟩
  exact hz ⟨a,(parameter_iff hw (e a)).mpr hc⟩

/-- All preimages of targets close to the cusp are close to the
marked root. The targets need not lie on a particular component. -/
theorem cusp_inverse (hw : WakeData α β m w) (hU : U ∈ 𝓝 w) :
    ∀ᶠ z in 𝓝 (1/4:ℂ), fiber α β m w z ⊆ U := by
  have ht := mem_interior_iff_mem_nhds.mpr hU
  have hi : fiber α β m w (1/4) ⊆ interior U :=
    fun _ he => ((StraightensTo.cusp he).mp rfl).symm ▸ ht
  exact (inverse_control hw isOpen_interior ht hi).mono fun _ hz => hz.trans interior_subset

theorem tendsto_root_of_tendsto_cusp {ι : Type} {l : Filter ι} {C D : ι → ℂ}
    (hw : WakeData α β m w) (he : ∀ᶠ i in l, StraightensTo α β m w (C i) (D i))
    (hd : Tendsto D l (𝓝 (1/4))) : Tendsto C l (𝓝 w) := by
  intro U hU
  change ∀ᶠ i in l, C i ∈ U
  filter_upwards [hd.eventually (cusp_inverse hw hU),he] with i hi hg
  exact hi hg

/-- If the limiting value has one preimage away from the root, a
lift converges to it as long as it stays outside a fixed neighborhood
of the root. This is valid for arbitrary filters and varying lifts. -/
theorem tendsto_of_unique_fiber {ι : Type} {l : Filter ι} {C D : ι → ℂ}
    (hw : WakeData α β m w) (he : ∀ᶠ i in l, StraightensTo α β m w (C i) (D i))
    (hd : Tendsto D l (𝓝 d)) (hu : fiber α β m w d = {c})
    (hV : V ∈ 𝓝 w) (hn : ∀ᶠ i in l, C i ∉ V) : Tendsto C l (𝓝 c) := by
  intro U hU
  change ∀ᶠ i in l, C i ∈ U
  have hi : fiber α β m w d ⊆ interior V ∪ interior U := by
    rw [hu,singleton_subset_iff]
    exact Or.inr (mem_interior_iff_mem_nhds.mpr hU)
  have hh := inverse_control hw (isOpen_interior.union isOpen_interior)
    (Or.inl (mem_interior_iff_mem_nhds.mpr hV)) hi
  filter_upwards [hd.eventually hh,he,hn] with i hi he hn
  exact interior_subset ((hi he).resolve_left fun hv => hn (interior_subset hv))

end LeanLibrary.Tuning
