module

public import LeanLibrary.ComplexDynamics.Schleicher.TunedRigidity

/-! Exact transport at all noncusp parameters and the unrestricted periodic singleton criterion. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting LeanLibrary.HyperbolicComponents

variable {x y : ℂ} {P : Root} {K : Set ℂ}

/-- In a decoration attached at the root, the separating pair can
be chosen to be the periodic characteristic pair of the copy itself. -/
theorem root_piece_cut (h : P ≠ cusp) (hk : AttachedPiece P x P.point K)
    (hx : x ≠ P.point) (hy : y ∈ P.locus) (hn : y ≠ P.point) : PeriodicCut x y := by
  have hw := (frame h).wake
  obtain ⟨a,U,H,A,hh,ha⟩ := reference_access hw
  have hl : ray h false ∈ ({direction (frame h).a,direction (frame h).b} : Set ℂ) := Or.inl rfl
  have hr : ray h true ∈ ({direction (frame h).a,direction (frame h).b} : Set ℂ) := Or.inr rfl
  have hg := (root_portrait hw).2.choose_spec
  have ht : TipPair (frame h).a (frame h).b (frame h).m A (1/4) (ray h false) (ray h true) :=
    ⟨fun e => hg.lower.ne (gap_injective hg.upper (left_mem_Icc.mpr hg.lower.le)
      (right_mem_Icc.mpr hg.lower.le) e),endpoint_cantor hw hl,endpoint_cantor hw hr,
      (ha.endpoint hw hl).trans (ha.endpoint hw hr).symm,by rw [ha.endpoint hw hl]; exact cusp_tip⟩
  refine ⟨_,_,ray_mem h false,_,ray_mem h true,ht.ne,hx,hn,?_⟩
  rw [← P.onM_cusp] at hk hx hn ⊢
  exact ht.separates h hw ha hh ⟨1/4,cusp_parameter⟩ hk hx y hy hn

theorem nonroot_periodic_in_copy (hy : y ∈ P.locus) (hn : y ≠ P.point) :
    periodicFiber y ⊆ P.locus := by
  intro x hx
  by_contra ho
  have h : P ≠ cusp := by rintro rfl; rw [cusp_locus] at ho; exact ho hx.1
  obtain ⟨d,hd,K,hk⟩ := decoration P hx.1 ho
  have hm := P.locus_subset hy
  rcases hd with hd|hd
  · rw [show d = ⟨1/4,cusp_parameter⟩ from Subtype.ext hd,P.onM_cusp] at hk
    have he : x ≠ P.point := fun e => ho (e.symm ▸ tunedTips_subset P (tunedTips_root P))
    exact (periodic_same_side hm hx).2 (root_piece_cut h hk he hy hn)
  have hi := hk.forced (periodic_connected hm).isPreconnected (fun _ hz => hz.1) hx
    ⟨y,mem_periodic hm,hy⟩
  have he : y = (P.onM d:ℂ) := (tuned_dyadic_periodic P d hd).subset (periodic_same_side hm hi)
  rw [he,tuned_dyadic_periodic P d hd] at hx
  exact ho ((show x = (P.onM d:ℂ) from hx).symm ▸
    tunedTips_subset P ((tunedTips_iff P d).mpr (Or.inr hd)))

/-- The noncusp case includes the interior and boundary of the main
cardioid, even when the periodic fiber is much larger than the full one. -/
theorem noncusp_transport (P : Root) (d : mandelbrotSet) (hn : (d:ℂ) ≠ 1/4) :
    periodicFiber (P.onM d) =
      {z | ∃ e : mandelbrotSet, (e:ℂ) ∈ periodicFiber d ∧ (P.onM e:ℂ) = z} := by
  have hi : (P.onM d:ℂ) ∈ P.locus := by rw [← P.range_onM]; exact ⟨d,rfl⟩
  have ht : (P.onM d:ℂ) ≠ P.point := by
    intro he
    exact hn ((onM_root_iff P cusp d).mp (by rwa [tune_cusp]))
  rw [← periodic_inter_copy,inter_eq_self_of_subset_left (nonroot_periodic_in_copy hi ht)]

theorem periodic_singleton_iff (P : Root) (d : mandelbrotSet) :
    periodicFiber (P.onM d) ⊆ {(P.onM d:ℂ)} ↔ periodicFiber d ⊆ {(d:ℂ)} := by
  refine ⟨trivial_before P d,fun h => ?_⟩
  have hn : (d:ℂ) ≠ 1/4 := by
    intro he
    rw [he,cusp_periodic_fiber] at h
    have h0 : (0:ℂ) = 1/4 := h (subset_closure zero_mem_mainCardioid)
    norm_num at h0
  rw [noncusp_transport P d hn]
  rintro z ⟨e,he,rfl⟩
  rw [show e = d from Subtype.ext (h he)]
  exact mem_singleton _

end LeanLibrary.Schleicher
