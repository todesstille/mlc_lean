module

public import LeanLibrary.ComplexDynamics.Tuning.ComponentReturn

/-! Matching captured components at a single fiber and promoting root uniqueness to the full disk. -/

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

open LeanLibrary.CanonicalRays LeanLibrary.MarkedStraightening LeanLibrary.PhaseCoincidence
open LeanLibrary.ClosedComponents LeanLibrary.HyperbolicBoundary

/-- The wake and its central component. In applications the final
inclusion follows from the characteristic gap at the root. -/
structure Seed (α β : ℝ) (m : ℕ) (w : ℂ) (J : Set ℂ) : Prop where
  wake : WakeData α β m w
  root : IsRoot (m+1) J w
  capture : closure J ⊆ returnLocus α β m w

theorem Seed.front (h : Seed α β m w J) : w ∈ frontier mandelbrotSet :=
  frontier_subset h.root.1 h.root.2.1

theorem Seed.of_gap (hw : WakeData α β m w) (hr : IsRoot (m+1) J w)
    (hg : CharacteristicGap w (seriesAt w) x α β m) : Seed α β m w J :=
  ⟨hw,hr,component_capture hr hw hg⟩

theorem Seed.component_continuity (h : Seed α β m w J) (hn : 0 < n)
    (hK : IsComponent ((m+1)*n) K) (hi : closure K ⊆ returnLocus α β m w)
    (hv : ∀ c ∈ closure K, StraightensTo α β m w c (f c)) :
    ContinuousOn f (closure K) := by
  by_cases hw : w ∈ closure K
  · have he : n = 1 := by
      by_contra ht
      exact higher_misses_root h.root hK (lt_mul_of_one_lt_right (Nat.succ_pos m)
        (show 1 < n by omega)) hw
    rw [he,mul_one] at hK
    obtain rfl := LeanLibrary.RationalAttachments.same_child hK h.root.1 hw h.root.2.1.1
    obtain ⟨T,ht⟩ := central_tuning_of_capture h.wake h.root h.capture
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (closure K).domRestrict f = fun z => (T.symm z : ℂ) :=
      funext fun z => ((ht z _).mp (hv z z.property)).symm
    rw [heq]
    exact continuous_subtype_val.comp T.symm.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  let e := inclusion hi
  have he : (closure K).domRestrict f = fun z => (parameter h.wake (e z) : ℂ) :=
    funext fun z => ((parameter_iff h.wake (e z)).mpr (hv z z.property)).symm
  rw [he,continuous_iff_continuousAt]
  intro z
  have hc : Continuous e := continuous_subtype_val.subtype_mk _
  exact continuous_subtype_val.continuousAt.comp ((continuous_off_root h.wake (e z)
    (fun he => hw ((show (z : ℂ) = w from he) ▸ z.property))).comp hc.continuousAt)

/-- A captured component through c maps onto the entire component
of the divided period through d. This applies also at a joint root. -/
theorem Seed.match_component (h : Seed α β m w J) (hn : 0 < n)
    (hK : IsComponent ((m+1)*n) K) (hi : closure K ⊆ returnLocus α β m w)
    (hD : IsComponent n D) (hc : c ∈ closure K) (hd : d ∈ closure D)
    (he : StraightensTo α β m w c d) (hF : DiskChart ((m+1)*n) K F)
    (hg : DiskChart n D g) (ht : t ∈ closedDisk) :
    StraightensTo α β m w (F t) (g t) := by
  classical
  let f := fun z => if hz : z ∈ closure K then (parameter h.wake ⟨z,hi hz⟩ : ℂ) else 0
  have hv (z : ℂ) (hz : z ∈ closure K) : StraightensTo α β m w z (f z) := by
    dsimp only [f]
    rw [dite_eq_left hz]
    exact parameter_spec h.wake ⟨z,hi hz⟩
  have hm : MapsTo F closedDisk (closure K) := image_subset_iff.mp (chart_image hF).2.1.subset
  have hu := (h.component_continuity hn hK hi hv).comp (chart_image hF).2.2 hm
  obtain ⟨hC,hg',hp⟩ := chart_recognition hn hu (by
    intro u hu
    have hl := hF.inside.locus_subset (hF.inside.backward hu)
    have hne : F u ≠ w := fun hw => h.front.2 (hw ▸ locus_interior _ hl)
    have hr := (hv (F u) (hm (ball_subset_closedBall hu))).attracting h.wake hne hn hl
    rw [hF.inside.right hu] at hr
    exact hr)
  have hy : d ∈ closure ((f ∘ F) '' disk) := by
    rw [← hg',Set.image_comp,(chart_image hF).2.1]
    exact ⟨c,hc,(hv c hc).unique h.wake he⟩
  have heq := LeanLibrary.RationalAttachments.same_child hC hD hy hd
  rw [← heq] at hg
  exact (show f (F t) = g t from hp g hg ht) ▸ hv (F t) (hm ht)

theorem cusp_label : LeanLibrary.ClosedComponents.Realizes 1 (1/4) 1 := by
  have he : IsFixedPt (quadraticMap (1/4)) (1/2) := by
    change ((1:ℂ)/2)^2 + 1/4 = 1/2
    norm_num
  refine ⟨_,minimalPeriod_eq_one_iff_isFixedPt.mpr he,?_⟩
  change deriv (quadraticMap (1/4)) (1/2) = 1
  rw [deriv_quadraticMap]
  norm_num

/-- Only the fiber over the root needs to be known. All other
fibers are tested against arbitrary source parameters. -/
theorem Seed.disk_fibers (h : Seed α β m w J) (hn : 0 < n)
    (hK : IsComponent ((m+1)*n) K) (hi : closure K ⊆ returnLocus α β m w)
    (hD : IsComponent n D) (hF : DiskChart ((m+1)*n) K F) (hg : DiskChart n D g)
    (h1 : ∀ c, StraightensTo α β m w c (g 1) ↔ c = F 1)
    (ht : t ∈ closedDisk) (c : ℂ) :
    StraightensTo α β m w c (g t) ↔ c = F t := by
  have hx : (1:ℂ) ∈ closedDisk := by simp [closedDisk]
  have hm := h.match_component hn hK hi hD
    ((chart_image hF).2.1.subset (mem_image_of_mem _ hx))
    ((chart_image hg).2.1.subset (mem_image_of_mem _ hx)) ((h1 _).mpr rfl) hF hg ht
  refine ⟨?_,fun he => he.symm ▸ hm⟩
  intro he
  by_cases hu : t = 1
  · subst t
    exact (h1 c).mp he
  have hd := (chart_image hg).2.1.subset (mem_image_of_mem g ht)
  have hl := (hg.multiplier t ht hu _ hd).mpr rfl
  have hc : c ≠ w := by
    intro hw
    rw [he.cusp.mpr hw] at hl
    exact hu (unique_label hn one_pos ht hx hl cusp_label).2
  obtain ⟨A,hA,hc',hi'⟩ := he.capture h.wake h.front hc hn ht hl
  obtain ⟨G,hG⟩ := uniformization_closed hA
  have hy := h.match_component hn hA hi' hD hc' hd he hG hg hx
  have hh := (h1 _).mp hy
  have hz : G 1 ∈ closure K := hh.symm ▸
    (chart_image hF).2.1.subset (mem_image_of_mem F hx)
  obtain rfl := LeanLibrary.RationalAttachments.same_child hA hK
    ((chart_image hG).2.1.subset (mem_image_of_mem G hx)) hz
  exact ((hF.multiplier t ht hu _ hc').mp (he.lift_label hc hn ht hl)).symm

end LeanLibrary.Tuning
