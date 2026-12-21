module

public import LeanLibrary.ComplexDynamics.Schleicher.Attachments

/-! Exact critical times at tuned dyadic tips. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.Tuning LeanLibrary.ExternalEscape LeanLibrary.MarkedWake
open LeanLibrary.WakePeriods LeanLibrary.MovingRayTurn LeanLibrary.Tuning.Root
open LeanLibrary.SatelliteNesting LeanLibrary.ReturnLocus LeanLibrary.MilnorGeometry
open LeanLibrary.RationalLanding LeanLibrary.CriticalVisits
open LeanLibrary.PeriodicParameterLanding LeanLibrary.CanonicalRays
open LeanLibrary.Tuning.CriticalRay LeanLibrary.PhaseCoincidence LeanLibrary.FixedPointAccess
open LeanLibrary.ClosedRay LeanLibrary.DividingFixedPoint

variable {x z u v : ℂ}
variable {P : Root} {α β : ℝ} {a c d w : ℂ} {m n : ℕ}
variable {i j : ℕ}

/-- The parameter ray of a dyadic tip is a dynamical access at the
critical value for that very parameter. -/
theorem dyadic_dynamic (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hl : ParameterLands u d) :
    RayEnd d (seriesAt d) u d ∧ NoReturn d ∧ PostcriticallyFinite d := by
  have hm := tip_member hu hl
  obtain ⟨ha,hb⟩ := dyadic_orbit hu hn hd (lands_cluster hl)
  obtain ⟨v,hv,he,hv'⟩ := backward_access hm one_pos DividingFixedPoint.one_direction.1 ha
  have hs : squareIter (n+1+1) v = squareIter (n+1) v := by rw [square_succ,he,one_pow]
  have hi := landing_in_impression hu hl
  have he' := dyadic_unique_access hu hn hd hi (mem_periodic hm) (dyadic_not_root hu hn hd hi)
    hv (critical_parameter hm hv hv' one_pos hs)
  refine ⟨⟨chosen_chart hm,hu,he'.symm ▸ hv'⟩,(critical_boundary hm hv hv' one_pos hs).2,
    of_relation one_pos (i := n+1) ?_⟩
  change (quadraticMap d)^[1] ((quadraticMap d)^[n+1] d) = _
  rw [← iterate_add_apply,Nat.add_comm 1]
  simpa [collisionSet,returnSample] using hb

private theorem fixed_dyadic (hm : d ∈ mandelbrotSet) (hs : x ≠ 0)
    (hx : IsFixedPt (quadraticMap d) x) (h : RayEnd d (seriesAt d) u x)
    (hv : RayEnd d (seriesAt d) 1 x) (he : squareIter n u = 1) : u = 1 := by
  induction n generalizing u with
  | zero => simpa [squareIter] using he
  | succ n ih =>
    have hh := ray_after h hm 1
    rw [(hx.iterate 1).eq] at hh
    rw [Nat.add_comm n 1,square_comp] at he
    have hu := ih hh he
    rw [show squareIter 1 u = u^2 by simp [squareIter]] at hu
    exact (sq_eq_one_iff.mp hu).resolve_right (no_opposite_access (chosen_chart hm) hs u
      ⟨h.unit,h.landing⟩ 1 ⟨hv.unit,hv.landing⟩)

/-- Exact preperiod of the critical value, tested at an arbitrary time. -/
theorem dyadic_time (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hl : ParameterLands u d) (i : ℕ) :
    (quadraticMap d)^[i] d ∈ periodicPts (quadraticMap d) ↔ squareIter i u = 1 := by
  obtain ⟨ha,hb,_⟩ := dyadic_dynamic hu hn hd hl
  have hm := tip_member hu hl
  have hi := ray_after ha hm i
  have ht := ray_after ha hm n
  rw [hd] at ht
  have hf : IsFixedPt (quadraticMap d) ((quadraticMap d)^[n] d) := by
    have ht' := ray_after ht hm 1
    rw [show squareIter 1 1 = 1 by simp [squareIter]] at ht'
    exact landing_unique ht'.landing ht.landing
  constructor
  · rintro ⟨k,hk,hper⟩
    have he : (quadraticMap d)^[i] d = (quadraticMap d)^[n] d := by
      have hh := (hper.mul_const n).eq
      rw [← iterate_add_apply] at hh
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le
        ((Nat.le_mul_of_pos_left n hk).trans (Nat.le_add_right (k*n) i))
      rw [show k*n+i = j+n by omega,iterate_add_apply,(hf.iterate j).eq] at hh
      exact hh.symm
    rw [he] at hi
    apply fixed_dyadic hm (no_zero hb n) hf hi ht (n := n)
    rw [← square_comp,Nat.add_comm i n,square_comp,hd]
    simp [squareIter]
  intro he
  rw [he] at hi
  rw [landing_unique hi.landing ht.landing]
  exact ⟨1,one_pos,hf.isPeriodicPt _⟩

/-- The denominator exponent is multiplied by the period of the copy,
even in the case of a shorter eventual cycle at a satellite root. -/
theorem tuned_dyadic_time (P : Root) (d : mandelbrotSet) (hu : ‖u‖ = 1) (hn : u ≠ 1)
    (hd : squareIter n u = 1) (hl : ParameterLands u d) (i : ℕ) :
    (quadraticMap (P.onM d))^[i] (P.onM d) ∈ periodicPts (quadraticMap (P.onM d)) ↔
      squareIter (i / P.time) u = 1 := by
  by_cases h : P = cusp
  · rw [h,onM_unit,id_eq,show cusp.time = 1 from rfl,Nat.div_one]
    exact dyadic_time hu hn hd hl _
  have hw := (frame h).wake
  obtain ⟨_,hs⟩ := seed_exists hw
  rw [← (frame h).length,(((P.wake_action hw).mp (P.onM_spec d)).periodic_time hs i)]
  exact dyadic_time hu hn hd hl _

theorem tuned_dyadic_misiurewicz (P : Root) (d : mandelbrotSet) (ht : (d:ℂ) ∈ dyadicTips) :
    PostcriticallyFinite (P.onM d) ∧ NoReturn (P.onM d) := by
  obtain ⟨u,hu,hn,⟨n,he⟩,hl⟩ := ht
  refine ⟨(acts_finite (P.onM_spec d)).mpr (dyadic_dynamic hu hn he hl).2.2,?_⟩
  intro k hk h
  have hh := (tuned_dyadic_time P d hu hn he hl 0).mp ⟨k,hk,h⟩
  exact hn (by simpa [squareIter] using hh)

theorem attachment_countable : attachmentTips.Countable := by
  apply Set.Countable.insert
  refine finite_countable.mono ?_
  rintro d ⟨u,hu,hn,⟨n,hd⟩,hl⟩
  exact (dyadic_dynamic hu hn hd hl).2.2

theorem tuned_tips_countable (P : Root) :
    {z | ∃ d : mandelbrotSet, (d:ℂ) ∈ attachmentTips ∧ (P.onM d:ℂ) = z}.Countable :=
  (attachment_countable.preimage Subtype.val_injective).image
    (fun d : mandelbrotSet => (P.onM d:ℂ))

/-- The periodic entry is at the marked vertex itself, including
when its exact period is a proper divisor of the return time. -/
theorem dyadic_mark (hw : WakeData α β m w) (hs : StraightensTo α β m w c d)
    (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hl : ParameterLands u d) (i : ℕ) :
    returnSample m i c = wakeMark α c ↔ squareIter i u = 1 := by
  have hm := tip_member hu hl
  have hne := mt hs.cusp.mpr (dyadic_not_root hu hn hd (landing_in_impression hu hl) cusp)
  obtain ⟨_,hc,_,_,_,_,G,H,hH⟩ := hs.resolve_left (fun h => hne h.1)
  have ho := (((return_locus_iff hw).mp hc).resolve_left hne).1
  have hh := (orbit_test hw ho G.marked).mp hc
  have he := value_normalization G.thick hh hH.topological
  have hv := trapped_cycle G.piece
  obtain ⟨_,_,hi',hk⟩ := conjugate_power hH.topological
    ((differentiable_quadraticMap c).iterate _).continuous
    (image_subset_iff.mp hv.onto.subset) i
  have he' : H (returnSample m i c) = (quadraticMap d)^[i] d := by
    simpa only [he,returnSample] using hk c (hi' hh)
  rw [← H.injective.eq_iff,he']
  constructor
  · intro h
    apply (dyadic_time hu hn hd hl i).mp
    rw [h]
    exact ⟨1,one_pos,(transfer_repels hH ((differentiable_quadraticMap c).iterate _)
      (image_subset_iff.mp hv.onto.subset) hv.vertex hv.fixed G.repels).1⟩
  intro hi
  have ha := ray_after (dyadic_dynamic hu hn hd hl).1 hm i
  rw [hi] at ha
  exact landing_unique ha.landing (individual_marks hw G hm hH).2.2.1

theorem attachment_iff (hw : WakeData α β m w) (hs : StraightensTo α β m w c d)
    (hd : d ∈ mandelbrotSet) :
    d ∈ attachmentTips ↔ c = w ∨ ∃ j : ℕ, returnSample m (j+1) c = wakeMark α c := by
  refine ⟨?_,straighten_tip hw hs hd⟩
  rintro (he|⟨u,hu,hn,⟨n,h⟩,hl⟩)
  · exact Or.inl (hs.cusp.mp he)
  exact Or.inr ⟨n,(dyadic_mark hw hs hu hn h hl _).mpr (by rw [square_succ,h,one_pow])⟩

end LeanLibrary.Schleicher
