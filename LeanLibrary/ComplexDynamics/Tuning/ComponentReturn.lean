module

public import LeanLibrary.ComplexDynamics.Tuning.ComponentCapture

/-! The image of an arbitrary captured component and the period of its marked return. -/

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

theorem root_chart_value (hr : IsRoot n J w) (hF : DiskChart n J F) : F 1 = w := by
  have hn := positive hr.1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨G,hG,h1⟩ := rooted_chart hr
  exact (chart_germ hF hG (by simp [closedDisk] : (1:ℂ) ∈ closedDisk)).eq_of_nhds.trans h1

theorem higher_misses_root (hr : IsRoot m J w) (hK : IsComponent n K) (hm : m < n) :
    w ∉ closure K := by
  intro hw
  obtain ⟨_,_,_,_,G,_,_,_,_,_,hG,_,_,_,_,_,he,_⟩ :=
    contact_of_intersection hr.1 hK hm ⟨hr.2.1.1,hw⟩
  obtain ⟨u,hu,_⟩ := unique_root hK
  have hh := root_chart_value hu hG
  rw [he] at hh
  subst u
  exact hm.ne ((least_return hr.2.2).unique (least_return hu.2.2))

/-- The critical value selects a phase in the small filled set even
when the attracting cycle has several turns under the return. -/
theorem attracting_in_return (hw : WakeData α β m w) (hc : c ∈ returnLocus α β m w)
    (hne : c ≠ w) (M : Geometry c α β m x y U D V)
    (hl : c ∈ locus ((m+1)*n)) :
    ∃ z ∈ staysIn ((quadraticMap c)^[m+1]) D,
      minimalPeriod (quadraticMap c) z = (m+1)*n ∧
        value ((m+1)*n) (c,z) = mu ((m+1)*n) c := by
  have ho := (((return_locus_iff hw).mp hc).resolve_left hne).1
  have hs := M.filled_set.2.2.1
  have hi : MapsTo ((quadraticMap c)^[m+1]) (staysIn ((quadraticMap c)^[m+1]) D)
      (staysIn ((quadraticMap c)^[m+1]) D) := image_subset_iff.mp hs.onto.subset
  have ht := (M.tests hw ho).1.mp hc
  rw [← M.thick.exactSet] at ht
  obtain ⟨a,ha⟩ := hl
  obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp (basin_data ha).1
  have hp : IsPeriodicPt (quadraticMap c) ((m+1)*n) a :=
    ha.period ▸ isPeriodicPt_minimalPeriod _ _
  refine ⟨(quadraticMap c)^[j] a,?_,(minimalPeriod_apply_iterate
    (show a ∈ periodicPts (quadraticMap c) from ⟨_,ha.pos,hp⟩) j).trans ha.period,?_⟩
  · have hm := hi.iterate n
    rw [← iterate_mul] at hm
    exact M.filled_set.1.isClosed.mem_of_tendsto hj' (Eventually.of_forall fun l => hm.iterate l ht)
  · exact (same_value ha ⟨j,Finset.mem_range.mp hj,rfl⟩).symm.trans (mu_eq ha).symm

theorem StraightensTo.attracting (h : StraightensTo α β m w c d) (hw : WakeData α β m w)
    (hne : c ≠ w) (hn : 0 < n) (hl : c ∈ locus ((m+1)*n)) :
    LeanLibrary.ClosedComponents.Realizes n d (mu ((m+1)*n) c) := by
  obtain ⟨_,hc,_,_,_,_,M,H,hH⟩ := h.resolve_left fun he => hne he.1
  rw [← M.thick.exactSet] at hH
  obtain ⟨z,hz,hp,hv⟩ := attracting_in_return hw hc hne M hl
  have hi := image_subset_iff.mp M.filled_set.2.2.1.onto.subset
  have hq := divided_period hH.topological hi (Nat.succ_pos m) hz hp (dvd_mul_right _ _)
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos m)] at hq
  have hf : ((quadraticMap c)^[m+1])^[n] z = z := by
    rw [← iterate_mul,← hp,iterate_minimalPeriod]
  unfold value at hv
  rw [iterate_mul] at hv
  have ht := disk_norm (ball_subset_closedBall (mu_mem _ hl))
  exact ⟨H z,hq,(realized_multiplier M.restriction.1.1 hH hz hn hf
    (hv.symm ▸ ht)).2.trans hv⟩

end LeanLibrary.Tuning
