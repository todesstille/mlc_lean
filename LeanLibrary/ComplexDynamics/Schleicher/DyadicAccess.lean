module

public import LeanLibrary.ComplexDynamics.Schleicher.SectorItinerary

/-! Dyadic parameter access and periodic separation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.MandelbrotUniformization LeanLibrary.DiskRadical LeanLibrary.ExternalEscape
open LeanLibrary.PeriodicParameterPair LeanLibrary.MovingRayTurn LeanLibrary.Tuning.Root
open LeanLibrary.SatelliteNesting LeanLibrary.FiniteRayCuts LeanLibrary.GapParameters
open LeanLibrary.RayExceptions LeanLibrary.ParabolicAccessPeriod LeanLibrary.ParameterFibers
open LeanLibrary.RationalLanding LeanLibrary.CriticalVisits LeanLibrary.CanonicalRays
open LeanLibrary.MilnorUniformization LeanLibrary.Tuning.CriticalRay
open LeanLibrary.PeriodicParameterLanding LeanLibrary.RayPersistence LeanLibrary.CompleteRays
open LeanLibrary.ClosedRay LeanLibrary.FiniteClusterLimit

variable {x y u v : ℂ}
variable {Q : Root} {m n : ℕ}
variable {t A : ℝ} {g : ℂ → ℂ}
variable {j k : ℕ}

private theorem radial_contact (hu : ‖u‖ = 1) (hx : x ∈ endPoints (parameterRay u)) :
    x ∈ impression u := by
  have hh : Tendsto (radiusPoint u) (𝓝[>] 0) (𝓝[puncturedBall] u) := by
    rw [nhdsWithin]
    exact tendsto_inf.mpr ⟨radial_limit u,tendsto_principal.mpr
      (eventually_mem_nhdsWithin.mono fun _ ht => (ray_arg hu ht).1)⟩
  apply ClusterPt.mono (show ClusterPt x (map (parameterRay u) (𝓝[>] 0)) from hx)
  have he := Filter.map_mono (m := mandelPoint) hh
  rw [map_map] at he
  exact he

private theorem dyadic_ne_periodic (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hp : 0 < j) (hv : periodicDirection j v) : u ≠ v := by
  rintro rfl
  have he := (periodic_multiple hv (Nat.dvd_mul_right j n)).2
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left n hp)
  rw [hk,square_comp,hd] at he
  exact hn (by simpa [squareIter] using he.symm)

private theorem dyadic_window (ht : t ∈ Ioo (0:ℝ) 1) (hd : squareIter n (direction t) = 1)
    (hx : x ∈ impression (direction t)) (hv : v ∈ parameterAccess x) : False := by
  have hn : direction t ≠ 1 := fun h =>
    ht.1.ne (unit_lift_unique (by norm_num) (Ioo_subset_Ico_self ht) (by rw [h]; simp [direction]))
  obtain ⟨j,hj,hv'⟩ := hv.2
  have he := dyadic_ne_periodic hn hd hj hv'
  obtain ⟨Q,g,hi,hu,ha,hb⟩ := dyadic_wake ht hd isClosed_singleton.isOpen_compl
    (show direction t ∈ ({v} : Set ℂ)ᶜ from he)
  let F := frame g
  have hw := F.wake
  have hz : x ≠ Q.point := by
    intro hz
    rw [hz,root_access hw] at hv
    rcases hv with h|h
    · exact ha (Eq.symm h)
    exact hb (Eq.symm (mem_singleton_iff.mp h))
  have hg := (root_portrait hw).2.choose_spec
  have h1 := dyadic_ne_periodic hn hd (Nat.succ_pos _) (period_of_return hg.leftReturn)
  have h2 := dyadic_ne_periodic hn hd (Nat.succ_pos _) (period_of_return hg.rightReturn)
  have he' := (impression_side hw (direction_norm _) hx hz h1 h2).mpr hi
  exact hu (in_wake_angle hw hv'.1 hv.1 he') (mem_singleton _)

theorem dyadic_not_root (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hx : x ∈ impression u) (Q : Root) : x ≠ Q.point := by
  obtain ⟨t,ht,rfl⟩ := normalized_direction hu
  have ht0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hn (by simp [direction]))
  obtain ⟨v,hv,hl⟩ := formal_parameter_ray Q.parabolic
  rintro rfl
  exact dyadic_window ⟨ht0,ht.2⟩ hd hx (v := v) ⟨hl,Q.time,Q.positive,hv.1⟩

theorem dyadic_unique_access (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hx : x ∈ impression u) (hy : y ∈ periodicFiber x) (hny : ∀ Q : Root, y ≠ Q.point)
    (hv : ‖v‖ = 1) (hl : ParameterLands v y) : u = v := by
  obtain ⟨t,ht,rfl⟩ := normalized_direction hu
  have ht0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hn (by simp [direction]))
  by_contra he
  obtain ⟨Q,g,hi,hs,_⟩ := dyadic_wake ⟨ht0,ht.2⟩ hd isClosed_singleton.isOpen_compl
    (show direction t ∈ ({v} : Set ℂ)ᶜ from he)
  have hw := (frame g).wake
  have hg := (root_portrait hw).2.choose_spec
  have h1 := dyadic_ne_periodic hn hd (Nat.succ_pos _) (period_of_return hg.leftReturn)
  have h2 := dyadic_ne_periodic hn hd (Nat.succ_pos _) (period_of_return hg.rightReturn)
  have hx' := dyadic_not_root hu hn hd hx Q
  have hs' := (impression_side hw hu hx hx' h1 h2).mpr hi
  have hc : y ∈ side g := by
    by_contra ho
    exact hy.2 ((periodic_iff (impression_member hu hx) hy.1).mpr
      ⟨Q,g,hx',hny Q,fun h => ho (h.mp hs')⟩)
  exact hs (in_wake_angle hw hv hl hc) (mem_singleton _)

/-- No hypothesis about landing is needed. A radial cluster point
already forces the critical orbit onto the endpoint of the zero ray. -/
theorem dyadic_orbit (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1)
    (hx : x ∈ endPoints (parameterRay u)) :
    landsAt x 1 ((quadraticMap x)^[n+1] x) ∧ x ∈ collisionSet 0 n := by
  have ha := radial_contact hu hx
  have hc := impression_member hu ha
  have hno := dyadic_not_root hu hn hd ha
  have hr : squareIter (n+1) u = squareIter n u := by rw [square_succ,hd,one_pow]
  have ht := after (cuts hu one_pos hr) 1
  have hf : x ∈ freeParameters (angles (squareIter 1 u)) := by
    apply (free_inside ht hc).mpr
    rintro ⟨_,⟨k,rfl⟩,hl⟩
    change ParameterLands (squareIter k (squareIter 1 u)) x at hl
    rw [← square_comp] at hl
    have hu' : ‖squareIter (1+k) u‖ = 1 := by simp [squareIter,norm_pow,hu]
    have he := dyadic_unique_access hu hn hd ha (mem_periodic hc) hno hu' hl
    exact dyadic_ne_periodic hn hd (by omega : 0 < 1+k)
      (show periodicDirection (1+k) u from ⟨hu,he.symm⟩) rfl
  have hh := forward_cluster ht hu (show u^2 ∈ angles (squareIter 1 u) from first _) hx hf
  have h1 := ray_after (show RayEnd x (seriesAt x) (squareIter 1 u) (quadraticMap x x) from
    ⟨chosen_chart hc,by simp [squareIter,norm_pow,hu],hh⟩) hc n
  rw [← square_comp,Nat.add_comm 1 n,hr,hd,← iterate_succ_apply] at h1
  have h2 := ray_after h1 hc 1
  rw [show squareIter 1 1 = 1 by simp [squareIter],← iterate_add_apply,
    show 1+(n+1) = n+2 by omega] at h2
  refine ⟨h1.landing,?_⟩
  simpa [collisionSet,returnSample] using landing_unique h2.landing h1.landing

theorem dyadic_lands (hu : ‖u‖ = 1) (hn : u ≠ 1) (hd : squareIter n u = 1) :
    ∃! x, ParameterLands u x := by
  obtain ⟨x,_,hl⟩ := parameter_converges hu ((collisions_finite 0 n).subset
    (fun _ hx => (dyadic_orbit hu hn hd hx).2))
  exact ⟨x,hl,fun _ h => parameter_landing_unique h hl⟩

end LeanLibrary.Schleicher
