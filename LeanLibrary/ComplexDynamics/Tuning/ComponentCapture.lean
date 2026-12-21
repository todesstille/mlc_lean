module

public import LeanLibrary.ComplexDynamics.Tuning.FiniteOrbit

/-! Capturing a whole hyperbolic component from one point of its closure. -/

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

open LeanLibrary.ClosedWake LeanLibrary.ChildInWake LeanLibrary.ClosedParameters
open LeanLibrary.SatelliteWakeMark LeanLibrary.LocalWake LeanLibrary.CriticalVisits
open LeanLibrary.CriticalReturnTests LeanLibrary.ClosedReturnMap LeanLibrary.CanonicalRays
open LeanLibrary.DynamicalRays LeanLibrary.FiniteFrontierTests
open LeanLibrary.FiniteReturnFrontier LeanLibrary.ExternalApproximants
open LeanLibrary.TowerCriticalVisits LeanLibrary.PeriodicLanding LeanLibrary.SatelliteAttachment

theorem sample_analytic (m j : ℕ) (c : ℂ) : AnalyticAt ℂ (returnSample m j) c := by
  have he (n : ℕ) : AnalyticAt ℂ (fun z : ℂ => (quadraticMap z)^[n] z) c := by
    induction n with
    | zero => exact analyticAt_id
    | succ n ih =>
      simp only [iterate_succ_apply']
      exact (ih.pow 2).add analyticAt_id
  unfold returnSample
  simp only [← iterate_mul]
  exact he _

theorem sample_avoids (h : MarkedReturn c α β m x y U) (j : ℕ)
    (hn : 0 < n) (ht : t ∈ closedDisk) (hl : LeanLibrary.ClosedComponents.Realizes n c t) :
    returnSample m j c ∉ frontier U := by
  intro hf
  have he := (sample_on_frontier h hf).1
  rcases (disk_norm ht).eq_or_lt with ht'|ht'
  · obtain ⟨_,_,M⟩ := closed_return_exists h.gap
    exact samples_miss (neutral_no_visit hn ht' hl (Nat.succ_pos m)
      (trapped_cycle M).fixed) m j he
  obtain ⟨z,hz,hv⟩ := hl
  obtain ⟨hc,_,hF,hb⟩ := basin_data (show Attracts n c z from ⟨hn,hz,hv.symm ▸ ht'⟩)
  have hy := hb ((hF.iterate (m+1)).iterate (j+1) hc)
  change returnSample m (j+1) c ∈ Dynamics.fatouSet _ at hy
  rw [he] at hy
  exact (landing_julia h.gap.landing.left.chart.toExternalSeries h.gap.landing.left.unit
    h.gap.landing.left.landing) hy

theorem component_label (h : IsComponent n J) (hc : c ∈ J) :
    ∃ t ∈ closedDisk, LeanLibrary.ClosedComponents.Realizes n c t := by
  obtain ⟨F,hF⟩ := uniformization_closed h
  obtain ⟨z,hz⟩ := hF.inside.locus_subset hc
  exact ⟨_,ball_subset_closedBall (mem_ball_zero_iff.mpr hz.attracting),z,hz.period,rfl⟩

/-- The witness may be a boundary point. Even a neutral irrational
cycle is enough to prevent collisions at all finite sample times. -/
theorem capture_by_label (hw : WakeData α β m w) (hfront : w ∈ frontier mandelbrotSet)
    (hc : c ∈ returnLocus α β m w) (hne : c ≠ w)
    (hj : IsComponent n J) (hx : c ∈ closure J) {p : ℕ} (hp : 0 < p)
    (ht : t ∈ closedDisk) (hl : LeanLibrary.ClosedComponents.Realizes p c t) :
    closure J ⊆ returnLocus α β m w := by
  obtain ⟨r,hr,_⟩ := unique_root hj
  obtain ⟨hs,hm,_,hm'⟩ := child_properties hr
  have ho := (((return_locus_iff hw).mp hc).resolve_left hne).1
  have hi : J ⊆ openWake α β w := by
    obtain ⟨F,hF⟩ := uniformization_closed hj
    apply connected_side (wake_open hw) (root_in_plane hw) hs hm
      (fun hw' => hfront.2 (locus_interior n (hF.inside.locus_subset hw')))
    rw [inter_comm]
    exact mem_closure_iff_nhds.mp hx _ ((wake_open hw).mem_nhds ho)
  have hu : insert c J ⊆ mandelbrotSet ∩ openWake α β w :=
    insert_subset ⟨hm' hx,ho⟩ (subset_inter hm hi)
  have ha := hs.subset_closure (subset_insert c J) (insert_subset hx subset_closure)
  apply closure_minimal _ (return_locus_compact hw).1.isClosed
  intro d hd
  refine mem_iInter.mpr fun j => ?_
  obtain ⟨y,U,H⟩ := return_at_mark hw (hm' hx) ho
  have h0 := (test_by_piece H).mp ((inside_sample hw (hm' hx) ho).mp (mem_iInter.mp hc j))
  have h1 := continue_piece hw ha hu (f:=returnSample m j) (fun u _ => sample_analytic m j u)
    (by
      rintro u (rfl|hu) x y U M
      · exact sample_avoids M j hp ht hl
      obtain ⟨a,ha,hl⟩ := component_label hj hu
      exact sample_avoids M j (positive hj) ha hl)
    (mem_insert c J) ⟨_,_,_,H,h0⟩ d (mem_insert_of_mem _ hd)
  obtain ⟨_,_,_,M,hM⟩ := h1
  exact (inside_sample hw (hm hd) (hi hd)).mpr ((test_by_piece M).mpr hM)

theorem label_component (hn : 0 < n) (ht : t ∈ closedDisk)
    (hl : LeanLibrary.ClosedComponents.Realizes n c t) :
    ∃ J, IsComponent n J ∧ c ∈ closure J := by
  rcases (disk_norm ht).eq_or_lt with he|he
  · obtain ⟨b,F,hb,hF,hc⟩ := neutral_component hn he hl
    exact ⟨_,⟨b,hb,rfl⟩,hc ▸ (chart_image (chart_of_extension hn hF)).2.1.subset
      (mem_image_of_mem _ ht)⟩
  obtain ⟨z,hz,hv⟩ := hl
  have hc : c ∈ locus n := ⟨z,hn,hz,hv.symm ▸ he⟩
  exact ⟨_,⟨c,hc,rfl⟩,subset_closure (mem_connectedComponentIn hc)⟩

theorem StraightensTo.capture (hg : StraightensTo α β m w c d) (hw : WakeData α β m w)
    (hfront : w ∈ frontier mandelbrotSet) (hc : c ≠ w)
    (hn : 0 < n) (ht : t ∈ closedDisk) (hl : LeanLibrary.ClosedComponents.Realizes n d t) :
    ∃ J, IsComponent ((m+1)*n) J ∧ c ∈ closure J ∧ closure J ⊆ returnLocus α β m w := by
  have hx := hg.lift_label hc hn ht hl
  obtain ⟨J,hj,hc'⟩ := label_component (Nat.mul_pos (Nat.succ_pos _) hn) ht hx
  exact ⟨J,hj,hc',capture_by_label hw hfront (hg.source hw) hc hj hc' (Nat.mul_pos (Nat.succ_pos _) hn) ht hx⟩

end LeanLibrary.Tuning
