module

public import LeanLibrary.ComplexDynamics.Schleicher.Punctures

/-! Detect a cusp or a dyadic attachment without a cardioid hypothesis. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.MarkedWake LeanLibrary.WakePeriods
open LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting LeanLibrary.ReturnLocus
open LeanLibrary.MilnorGeometry LeanLibrary.CriticalVisits LeanLibrary.Tuning.CriticalRay
open LeanLibrary.PhaseCoincidence

variable {x y z u : ℂ} {U : Set ℂ}
variable {P : Root} {α β : ℝ} {a c d w : ℂ} {m n : ℕ}
variable {E C : Set ℂ}

/-- The actual marked vertex has the zero dynamical access after
straightening. This excludes spurious algebraic contacts such as 0. -/
theorem straighten_tip (hw : WakeData α β m w) (hs : StraightensTo α β m w c d)
    (hd : d ∈ mandelbrotSet)
    (ht : c = w ∨ ∃ j : ℕ, returnSample m (j+1) c = wakeMark α c) :
    d ∈ attachmentTips := by
  rcases hs with ⟨_,he⟩ | ⟨hne,hc,y,U,D,V,G,H,hH⟩
  · exact Or.inl he
  obtain ⟨j,hj⟩ := ht.resolve_left hne
  have ho := (((return_locus_iff hw).mp hc).resolve_left hne).1
  have hh := (orbit_test hw ho G.marked).mp hc
  have he := value_normalization G.thick hh hH.topological
  have hv := trapped_cycle G.piece
  have hl := (individual_marks hw G hd hH).2.2.1
  obtain ⟨_,_,hi',hk⟩ := conjugate_power hH.topological
    ((differentiable_quadraticMap c).iterate _).continuous
    (image_subset_iff.mp hv.onto.subset) (j+1)
  have he' := hk c (hi' hh)
  rw [he] at he'
  have hr : (quadraticMap d)^[j+1] d = H (wakeMark α c) := he'.symm.trans (congrArg H hj)
  rw [← hr] at hl
  obtain ⟨u,hu,hu',hl'⟩ := backward_access hd one_pos DividingFixedPoint.one_direction.1 hl
  have ha := critical_parameter hd hu hl' one_pos (i := j+1) (by rw [square_succ,hu',one_pow])
  refine Or.inr ⟨u,hu,?_,⟨j+1,hu'⟩,ha⟩
  rintro rfl
  have hf := (transfer_repels hH ((differentiable_quadraticMap c).iterate _)
    (image_subset_iff.mp hv.onto.subset) hv.vertex hv.fixed G.repels).1
  have hi : IsIntegral ℤ d := integral_of_repetition (Polynomial.X : Polynomial ℤ) (by simp)
    (Polynomial.aeval_X d) (show j+1 < j+1+1 by omega)
    (by rw [iterate_succ_apply',hr]; exact hf)
  exact exclude_periodic hi one_pos DividingFixedPoint.one_direction.1 ha

/-- The crossing point belongs to the explicit, simultaneously
removable set. The prefix can be primitive or satellite. -/
theorem crossing_tip (P : Root) (hc : IsPreconnected C) (hk : IsCompact C)
    (hi : C ⊆ mandelbrotSet) (hx : x ∈ C) (ht : x ∈ P.locus) (he : ¬ C ⊆ P.locus) :
    ∃ d : mandelbrotSet, (d:ℂ) ∈ attachmentTips ∧ (P.onM d:ℂ) ∈ C := by
  by_cases h : P = cusp
  · rw [h,cusp_locus] at he
    exact (he hi).elim
  have hw := (frame h).wake
  rw [P.locus_eq hw] at ht he
  obtain ⟨z,hz,hz',hf⟩ := first_contact hw hc hk hi hx ht he
  rw [← P.locus_eq hw,← P.range_onM] at hz'
  obtain ⟨d,rfl⟩ := hz'
  exact ⟨d,straighten_tip hw ((P.wake_action hw).mp (P.onM_spec d)) d.2 hf,hz⟩

/-- Even simultaneous removal of any subset of the marked values
leaves the full tuned copy connected. -/
theorem copy_punctures (P : Root) (he : E ⊆ attachmentTips) :
    IsConnected (P.locus \ {z | ∃ d : mandelbrotSet, (d:ℂ) ∈ E ∧ (P.onM d:ℂ) = z}) := by
  let f (z : mandelbrotSet) := (P.onM z:ℂ)
  have hh : Injective f := Subtype.val_injective.comp P.closedEmbedding_onM.injective
  let A := {d : mandelbrotSet | (d:ℂ) ∈ E}
  have hi : (Subtype.val : mandelbrotSet → ℂ) '' (univ \ A) = mandelbrotSet \ E := by
    ext z
    constructor
    · rintro ⟨d,h,rfl⟩
      exact ⟨d.2,h.2⟩
    exact fun h => ⟨⟨z,h.1⟩,⟨mem_univ _,h.2⟩,rfl⟩
  have hc : IsConnected (univ \ A) := by
    have hu := punctures_connected he
    rw [← hi] at hu
    exact ⟨Set.image_nonempty.mp hu.nonempty,IsInducing.subtypeVal.isPreconnected_image.mp hu.2⟩
  have hf := hc.image f (continuous_subtype_val.comp P.continuous_onM).continuousOn
  rw [image_sdiff hh,image_univ] at hf
  rw [← P.range_onM]
  exact hf

/-- A sharp list of possible witnesses to failure of periodic transport.
At a dyadic witness the untuned point is the witness itself. -/
theorem outside_tip (P : Root) (x : mandelbrotSet)
    (he : ¬ periodicFiber (P.onM x) ⊆ P.locus) :
    ((x:ℂ) ∈ closure mainCardioid ∧ P.point ∈ periodicFiber (P.onM x)) ∨
    (x:ℂ) ∈ dyadicTips := by
  have h := (P.onM x).property
  obtain ⟨d,hd,hs⟩ := crossing_tip P (periodic_connected h).isPreconnected
    (periodic_compact h) (fun _ hz => hz.1) (mem_periodic h)
    (by rw [← P.range_onM]; exact ⟨x,rfl⟩) he
  have hh : (x:ℂ) ∈ periodicFiber d :=
    periodic_same_side x.2 ⟨d.2,mt (periodic_tuning P x d).mpr hs.2⟩
  rcases hd with hd|hd
  · have hd' : d = ⟨1/4,cusp_parameter⟩ := Subtype.ext hd
    rw [hd',P.onM_cusp] at hs
    rw [hd',Subtype.coe_mk,cusp_periodic_fiber] at hh
    exact Or.inl ⟨hh,hs⟩
  have ht := hd
  obtain ⟨u,hu,hn,⟨n,hk⟩,hl⟩ := hd
  rw [dyadic_periodic_fiber hu hn hk hl,mem_singleton_iff] at hh
  exact Or.inr (hh.symm ▸ ht)

theorem transport_off_tips (P : Root) (x : mandelbrotSet) (ho : (x:ℂ) ∉ closure mainCardioid)
    (hn : (x:ℂ) ∉ dyadicTips) :
    periodicFiber (P.onM x) =
      {z | ∃ y : mandelbrotSet, (y:ℂ) ∈ periodicFiber x ∧ (P.onM y:ℂ) = z} := by
  have hh : periodicFiber (P.onM x) ⊆ P.locus := by
    by_contra he
    exact (outside_tip P x he).elim (fun h => ho h.1) hn
  rw [← periodic_inter_copy,inter_eq_self_of_subset_left hh]

end LeanLibrary.Schleicher
