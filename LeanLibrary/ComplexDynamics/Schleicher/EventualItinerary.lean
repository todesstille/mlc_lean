module

public import LeanLibrary.ComplexDynamics.Schleicher.Kneading

/-! Eventually periodic itineraries and equality of analytic ray tips. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.Tuning.Root LeanLibrary.FiniteRayCuts
open LeanLibrary.Tuning.CriticalRay LeanLibrary.PeriodicDirections LeanLibrary.AngleItinerary
open LeanLibrary.FreeLanding LeanLibrary.ItineraryCriterion LeanLibrary.FreePeriodicReturn
open LeanLibrary.FreeComponents LeanLibrary.FreePortrait LeanLibrary.RayNormalFamily
open LeanLibrary.CompleteRays

variable {u v : ℂ} {c d w : ℂ} {L : Set ℂ} {k N : ℕ}

private theorem pull_tip_equality (h : FiniteCuts L) (hd : d ∈ freeParameters L)
    (hu : u ∈ L) (hv : v ∈ L)
    (hs : ∀ i < N, 0 < ‖tipAt d u i + tipAt d v i‖)
    (he : ∀ᶠ z in 𝓝 d, tipAt z u N = tipAt z v N) :
    ∀ᶠ z in 𝓝 d, freeTip z u = freeTip z v := by
  induction N with
  | zero => simpa [tipAt,squareIter] using he
  | succ N ih =>
    have hh : ContinuousAt (fun z => ‖tipAt z u N + tipAt z v N‖) d :=
      ((free_analytic h (angle_iterate h.system hu N) d hd).continuousAt.add
        (free_analytic h (angle_iterate h.system hv N) d hd).continuousAt).norm
    apply ih (fun i hi => hs i (by omega))
    filter_upwards [he,hh.eventually (lt_mem_nhds (hs N (Nat.lt_succ_self N))),
      (free_part_open hd).mem_nhds (mem_connectedComponentIn hd)] with z hz ht hm
    have hc := connectedComponentIn_subset _ _ hm
    have hp : (tipAt z u N - tipAt z v N) * (tipAt z u N + tipAt z v N) = 0 := by
      rw [mul_comm,← sq_sub_sq]
      rw [← tip_at_step h hc hu,← tip_at_step h hc hv,quadraticMap_def,quadraticMap_def] at hz
      exact sub_eq_zero.mpr (add_right_cancel hz)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (norm_pos_iff.mp ht))

/-- Two directions with a common eventually periodic clock. The
first N symbols matter even when the remaining orbit is periodic. -/
theorem eventual_itinerary (h : FiniteCuts L) (hc : c ∈ freeParameters L)
    (hu : u ∈ L) (hv : v ∈ L) (hw : ‖w‖ = 1) (hn : w ∉ L)
    (hm : MapsTo (parameterRay w) (Ioi 0) (freePart L c)) (hp : 0 < k)
    (ha : squareIter k (squareIter N u) = squareIter N u)
    (hb : squareIter k (squareIter N v) = squareIter N v) (hs : sameItinerary w u v) :
    freeTip c u = freeTip c v := by
  have ht : sameItinerary w (squareIter N u) (squareIter N v) := by
    intro i
    rw [← square_comp,← square_comp]
    exact hs _
  have hx := angle_iterate h.system hu N
  have hy := angle_iterate h.system hv N
  have hh := (itinerary_iff h hc hp hx hy ha hb hw hn hm).mpr ht
  obtain ⟨H,hH,he⟩ := ((ray_point hm).and (eventually_expand h hu hv hw hn hs N)).exists
  have hd := connectedComponentIn_subset _ _ hH
  have hy' := (free_pair_iff h hc hH hp hx hy ha hb).mp hh
  exact far_extend (free_analytic h hu) (free_analytic h hv) hc hH
    (pull_tip_equality h hd hu hv (fun i hi => zero_lt_one.trans (he i hi))
      (free_pair_near h hd hp hx hy ha hb hy'))

theorem eventual_itinerary_iff (h : FiniteCuts L) (hc : c ∈ freeParameters L)
    (hu : u ∈ L) (hv : v ∈ L) (hw : ‖w‖ = 1) (hn : w ∉ L)
    (hm : MapsTo (parameterRay w) (Ioi 0) (freePart L c)) (hp : 0 < k)
    (ha : squareIter k (squareIter N u) = squareIter N u)
    (hb : squareIter k (squareIter N v) = squareIter N v) :
    freeTip c u = freeTip c v ↔ sameItinerary w u v := by
  refine ⟨?_,eventual_itinerary h hc hu hv hw hn hm hp ha hb⟩
  intro he
  have hh (i : ℕ) : tipAt c u i = tipAt c v i := by
    rw [tipAt,tipAt,← free_tip_iterate h hu hc,← free_tip_iterate h hv hc,he]
  have hs (i : ℕ) (_hi : i < N) : 0 < ‖tipAt c u i + tipAt c v i‖ := by
    have hn' : tipAt c v i ≠ 0 := by
      intro hz
      apply avoids_tip h (angle_iterate h.system hv (i+1)) hc
      change tipAt c v (i+1) = c
      rw [← tip_at_step h hc hv,hz,quadraticMap_zero_right]
    rw [hh i,← two_mul,norm_pos_iff]
    exact mul_ne_zero two_ne_zero hn'
  have hg := pull_tip_equality h hc hu hv hs
    (free_pair_near h hc hp (angle_iterate h.system hu N) (angle_iterate h.system hv N) ha hb (hh N))
  apply itinerary_necessary h hu hv hw hn
  filter_upwards [ray_point hm] with H hH
  have hd := connectedComponentIn_subset _ _ hH
  exact equal_symbols h hd hu hv (far_extend (free_analytic h hu) (free_analytic h hv) hd
    (part_symmetric hc hH) hg)

end LeanLibrary.Schleicher
