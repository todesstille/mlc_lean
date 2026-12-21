module

public import LeanLibrary.ComplexDynamics.Tuning.RayWindows

/-! Parabolic sample times are read from either parameter ray. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake LeanLibrary.SatelliteNesting
open LeanLibrary.ParabolicRoots LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.ProperComponent
open LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays LeanLibrary.PeriodicParameterPair
open LeanLibrary.CharacteristicPair LeanLibrary.ParabolicAccessPeriod LeanLibrary.ClosedReturnMap
open LeanLibrary.CriticalReturnTests LeanLibrary.NestedWakes LeanLibrary.InteriorRooms
open LeanLibrary.CriticalSymmetry LeanLibrary.ExternalEscape LeanLibrary.FullPrimaryPortrait
open LeanLibrary.NeutralChords

variable {c w x y z u v : ℂ} {m n j k : ℕ} {α β : ℝ} {U : Set ℂ} {g : ℂ → ℂ}

theorem sample_window (h : MarkedReturn c α β m x y U) (hp : Parabolic n c)
    (hn : 1 < n) (hu : u ∈ parameterAccess c) (k : ℕ) :
    (quadraticMap c)^[k] c ∈ closure U ↔ squareIter k u ∈ openWindows α β m := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨z,a,b,hz,_,hg,_,ha⟩ := characteristic_pair hp hn
  obtain ⟨V,v,hv⟩ := closed_return_exists hg
  obtain ⟨B,hB,hc,_,hb,_⟩ := root_room hv hz.time
  have hu' : u ∈ allAccess (seriesAt c) z := by
    rw [ha] at hu
    rcases hu with rfl|hu
    · exact hz.arc.left
    · exact (show u = direction b from hu).symm ▸ hz.arc.right
  obtain ⟨hr,ht⟩ := neutral_forward hz.time (parabolic_model hp) hu' k
  have he := unit_off_cut h hr
  let f := (quadraticMap c)^[k]
  have hs : IsPreconnected (insert (f z) (f '' B)) :=
    (hB.connected.isPreconnected.image f (continuous_quadratic_iterate c k).continuousOn).subset_closure
      (subset_insert _ _) (insert_subset (image_closure_subset_closure_image
        (continuous_quadratic_iterate c k) (mem_image_of_mem f hb)) subset_closure)
  have hd : Disjoint (insert (f z) (f '' B)) (frontier U) := by
    obtain ⟨W,t,hw⟩ := closed_return_exists h.gap
    have huW := single_return_piece h (show MarkedReturn c α β m x t W from
      ⟨h.gap,h.repels,hw.result⟩)
    apply disjoint_left.mpr
    rintro a (rfl|⟨b,hb,rfl⟩)
    · exact he
    · rw [huW]
      exact cut_clear hw ((interior_forward c).iterate k ((room_interior hB).1 hb))
  have hm : f c ∈ insert (f z) (f '' B) := mem_insert_of_mem _ (mem_image_of_mem _ hc)
  have hx : f z ∈ insert (f z) (f '' B) := mem_insert _ _
  rw [nonfrontier_closure h.piece.degree.source (disjoint_left.mp hd hm), ← landing_windows h ht he]
  exact ⟨fun hi => side_enters hs h.piece.degree.source hd ⟨_,hm,hi⟩ hx,
    fun hi => side_enters hs h.piece.degree.source hd ⟨_,hx,hi⟩ hm⟩

theorem root_sample_test (h : WakeData α β m w) (hc : c ∈ openWake α β w)
    (hp : Parabolic n c) (hn : 1 < n) (hu : u ∈ parameterAccess c) :
    c ∈ returnLocus α β m w ↔
      ∀ j : ℕ, squareIter ((m+1)*j) u ∈ openWindows α β m := by
  have hm := parabolic_in_set hp
  obtain ⟨x,y,U,g⟩ := realized_return h hm hc
  rw [orbit_test h hc g,return_criterion hm]
  apply forall_congr'
  intro j
  rw [← iterate_mul]
  exact sample_window g hp hn hu _

end LeanLibrary.Tuning
