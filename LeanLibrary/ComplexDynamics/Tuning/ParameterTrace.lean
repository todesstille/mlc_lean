module

public import LeanLibrary.ComplexDynamics.Tuning.WindowLimit

/-! Limit pairs of periodic parameter directions and their marked landing points. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TauCeti
open scoped ENNReal NNReal Topology
open LeanLibrary.Surgery LeanLibrary.DiskRadical LeanLibrary.MarkedWake
open LeanLibrary.HyperbolicComponents LeanLibrary.ReturnLocus LeanLibrary.DynamicalRays
open LeanLibrary.PeriodicParameterPair LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding
open LeanLibrary.ParameterFibers LeanLibrary.MandelbrotUniformization

variable {c d w z u v : ℂ} {m n i N : ℕ} {α β : ℝ}

/-- All periodic parameter rays landing in the marked return locus. -/
def periodicTrace (α β : ℝ) (m : ℕ) (w : ℂ) :=
  {z : ℂ × ℂ | z.2 ∈ returnLocus α β m w ∧ z.1 ∈ parameterAccess z.2}

theorem periodic_projection (h : WakeData α β m w) :
    Prod.fst '' periodicTrace α β m w = ⋃ N > 0, returnAngles α β m N := by
  ext u
  constructor
  · rintro ⟨⟨v,d⟩,⟨hd,hl,n,hn,hv⟩,rfl⟩
    exact mem_iUnion₂.mpr ⟨n,hn,(return_angle_iff h hn (periodic_multiple hv
      (dvd_mul_left _ (m+1))) hl).mpr hd⟩
  intro hu
  obtain ⟨n,hn,hv⟩ := mem_iUnion₂.mp hu
  have hp := Nat.mul_pos (Nat.succ_pos m) hn
  obtain ⟨c,hc,_⟩ := periodic_parameter_landing hp hv.1
  exact ⟨(u,c),⟨(return_angle_iff h hn hv.1 hc).mp hv,hc,_,hp,hv.1⟩,rfl⟩

theorem trace_bound (h : WakeData α β m w) :
    closure (periodicTrace α β m w) ⊆ angularCantor α β m ×ˢ returnLocus α β m w := by
  refine closure_minimal ?_ ((cantor_compact _ _ _).isClosed.prod
    (return_locus_compact h).1.isClosed)
  intro z hz
  have ht := mem_image_of_mem Prod.fst hz
  rw [periodic_projection h] at ht
  obtain ⟨_,_,hu⟩ := mem_iUnion₂.mp ht
  exact ⟨hu.2,hz.1⟩

theorem trace_compact (h : WakeData α β m w) :
    IsCompact (closure (periodicTrace α β m w)) :=
  ((cantor_compact _ _ _).prod (return_locus_compact h).1).of_isClosed_subset
    isClosed_closure (trace_bound h)

theorem angular_closure (h : WakeData α β m w) :
    closure (Prod.fst '' periodicTrace α β m w) = angularCantor α β m := by
  refine Subset.antisymm (closure_minimal (fun _ hz => ?_) (cantor_compact _ _ _).isClosed) ?_
  · obtain ⟨z,hz,rfl⟩ := hz
    exact (trace_bound h (subset_closure hz)).1
  intro u hu
  obtain ⟨s,hs,he⟩ := orbit_in_arc h hu 0
  change u = direction s at he
  subst u
  choose t ht d hd hl hv _hb hdist using fun n => angular_approximation h hs hu (Nat.succ_pos n)
  have hc : Tendsto t atTop (𝓝 s) := by
    have hh := (tendsto_pow_atTop_atTop_of_one_lt
      (show (1:ℝ) < 2^(m+1) by linarith [scale_gt_two h])).const_div_atTop (β-α)
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => (dist_comm _ _).trans_le (hdist i))
      (hh.comp (tendsto_add_atTop_nat 1))
  have hr : Continuous direction := by unfold LeanLibrary.DynamicalRays.direction; fun_prop
  rw [periodic_projection h]
  exact mem_closure_of_tendsto ((hr.tendsto s).comp hc)
    (Eventually.of_forall fun i => mem_iUnion₂.mpr ⟨_,Nat.succ_pos i,hv i⟩)

theorem trace_projection (h : WakeData α β m w) :
    Prod.fst '' closure (periodicTrace α β m w) = angularCantor α β m := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hz => (trace_bound h hz).1) ?_
  rw [← angular_closure h]
  exact closure_minimal (image_mono subset_closure) ((trace_compact h).image continuous_fst).isClosed

/-- This is cluster membership for unrestricted approaches in the exterior
coordinate. It does not assert radial landing at the limiting angle. -/
theorem trace_impression (hz : (u,c) ∈ closure (periodicTrace α β m w)) :
    MapClusterPt c (𝓝[puncturedBall] u) mandelPoint := by
  rw [mapClusterPt_iff_frequently]
  intro S hs
  rw [frequently_nhdsWithin_iff,frequently_iff]
  intro T ht
  have he : interior T ×ˢ interior S ∈ 𝓝 (u,c) :=
    prod_mem_nhds (interior_mem_nhds.mpr ht) (interior_mem_nhds.mpr hs)
  obtain ⟨⟨v,d⟩,⟨hv,hd⟩,_,hl,n,_,hp⟩ := mem_closure_iff_nhds.mp hz _ he
  have hr : Continuous (radiusPoint v) := by unfold radiusPoint; fun_prop
  have hv' : Tendsto (radiusPoint v) (𝓝[>] 0) (𝓝 v) := by
    simpa [radiusPoint] using (hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have ht' : ∀ᶠ t in 𝓝[>] (0:ℝ), radiusPoint v t ∈ T := hv' (mem_interior_iff_mem_nhds.mp hv)
  have hd' : ∀ᶠ t in 𝓝[>] (0:ℝ), parameterRay v t ∈ S := hl (mem_interior_iff_mem_nhds.mp hd)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs,hp'⟩ := (ht'.and (hd'.and hh)).exists
  exact ⟨_,ht,hs,(ray_arg hp.1 hp').1⟩

theorem angular_impression (h : WakeData α β m w) (hu : u ∈ angularCantor α β m) :
    ∃ c ∈ returnLocus α β m w, MapClusterPt c (𝓝[puncturedBall] u) mandelPoint := by
  obtain ⟨⟨v,c⟩,hz,rfl⟩ := (trace_projection h).symm.subset hu
  exact ⟨c,(trace_bound h hz).2,trace_impression hz⟩

end LeanLibrary.Tuning
