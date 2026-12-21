module

public import LeanLibrary.ComplexDynamics.Schleicher.EventualItinerary

/-! Critical orbit relations from kneading, with a uniform time bound on a fiber. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.Tuning
open LeanLibrary.ExternalEscape LeanLibrary.MovingRayTurn LeanLibrary.Tuning.Root
open LeanLibrary.FiniteRayCuts LeanLibrary.RationalLanding LeanLibrary.CanonicalRays
open LeanLibrary.Tuning.CriticalRay LeanLibrary.SatelliteSimplicity LeanLibrary.RayPersistence
open LeanLibrary.FarAsymptotic LeanLibrary.AngleItinerary LeanLibrary.FreeLanding
open LeanLibrary.FreeComponents LeanLibrary.CompleteRays

variable {u v : ℂ} {c d : ℂ} {j i : ℕ} {k : ℕ}

/-- A rational access to the critical value, with no bound on its
preperiod or period in the definition. -/
def CriticalAccess (c u : ℂ) : Prop :=
  c ∈ mandelbrotSet ∧ ‖u‖ = 1 ∧ landsAt c u c ∧
  ∃ i k : ℕ, 0 < k ∧ squareIter (i+k) u = squareIter i u

theorem CriticalAccess.parameter (h : CriticalAccess c u) : ParameterLands u c := by
  obtain ⟨hc,hu,hl,i,k,hk,he⟩ := h
  exact critical_parameter hc hu hl hk he

theorem CriticalAccess.nonroot (h : CriticalAccess c u) (P : Root) : c ≠ P.point := by
  obtain ⟨hc,hu,hl,i,k,hk,he⟩ := h
  have hi : IsIntegral ℤ c := integral_of_repetition (Polynomial.X : Polynomial ℤ) (by simp)
    (Polynomial.aeval_X _) (show i < i+k by omega) (critical_relation hc hu hl he).symm
  exact integral_not_root hi P

theorem CriticalAccess.of_repelling (hc : c ∈ mandelbrotSet) (hk : 0 < k)
    (hp : IsPeriodicPt (quadraticMap c) k ((quadraticMap c)^[i] c))
    (hr : 1 < ‖deriv ((quadraticMap c)^[k]) ((quadraticMap c)^[i] c)‖) :
    ∃ u, CriticalAccess c u := by
  obtain ⟨m,hm,u,hu,he,hl⟩ := accessible hc hk hp hr
  exact ⟨u,hc,hu,hl,i,m,hm,by rw [square_comp]; exact he.2⟩

theorem CriticalAccess.tail (h : CriticalAccess c u) :
    FiniteCuts (angles (squareIter 1 u)) ∧ c ∈ freeParameters (angles (squareIter 1 u)) ∧
    u ∉ angles (squareIter 1 u) ∧
    MapsTo (parameterRay u) (Ioi 0) (freePart (angles (squareIter 1 u)) c) := by
  have hl := h.parameter
  obtain ⟨hc,hu,ht,i,k,hk,he⟩ := h
  have hh := after (cuts hu hk he) 1
  have hf : c ∈ freeParameters (angles (squareIter 1 u)) := by
    apply (free_inside hh hc).mpr
    rintro ⟨_,⟨j,rfl⟩,hj⟩
    change ParameterLands (squareIter j (squareIter 1 u)) c at hj
    rw [← square_comp] at hj
    have := (critical_parameter_exact hc hu ht hk he _).mp hj
    omega
  have hn : u ∉ angles (squareIter 1 u) :=
    fun hm => (free_inside hh hc).mp hf ⟨_,hm,hl⟩
  have ho := (free_part_open hf).mem_nhds (mem_connectedComponentIn hf)
  obtain ⟨t,ht',ht''⟩ := (eventually_mem_nhdsWithin.and (hl.eventually ho)).exists
  exact ⟨hh,hf,hn,entire_ray ht'' hu ht' rfl (ray_free hh hu hn)⟩

/-- A repetition of the kneading tail forces the same repetition of
the critical orbit. No dependence on the time of the supplied access. -/
theorem CriticalAccess.orbit_iff (h : CriticalAccess c u) (hi : 0 < i) (hj : 0 < j)
    : (quadraticMap c)^[i] c = (quadraticMap c)^[j] c ↔
      ∀ n : ℕ, kneading u (i+n) = kneading u (j+n) := by
  obtain ⟨hl,hc,hn,hm⟩ := h.tail
  obtain ⟨hx,hu,ha,N,k,hk,he⟩ := h
  have mem {m : ℕ} (hm : 0 < m) : squareIter m u ∈ angles (squareIter 1 u) :=
    ⟨m-1,by dsimp only; rw [← square_comp,show 1+(m-1) = m by omega]⟩
  have tip {m : ℕ} (h : 0 < m) : (quadraticMap c)^[m] c = freeTip c (squareIter m u) :=
    landing_unique (ray_after ⟨chosen_chart hx,hu,ha⟩ hx m).landing
      (free_lands_inside hl (mem h) hc hx)
  rw [tip hi,tip hj]
  have hp (m : ℕ) : squareIter k (squareIter N (squareIter m u)) =
      squareIter N (squareIter m u) := by
    rw [show squareIter N (squareIter m u) = squareIter (m+N) u by rw [square_comp]]
    exact (late_period hu he (by omega : N ≤ m+N)).2
  rw [eventual_itinerary_iff hl hc (mem hi) (mem hj) hu hn hm hk (hp i) (hp j)]
  apply forall_congr'
  intro n
  unfold kneading
  rw [← square_comp,← square_comp,div_left_inj₀ (show angularRoot u u ≠ 0 from norm_ne_zero_iff.mp
    (by rw [angular_unit hu hu]; exact one_ne_zero))]

theorem CriticalAccess.same_clock (h : CriticalAccess c u) (g : CriticalAccess d v)
    (hf : d ∈ periodicFiber c) (i j : ℕ) :
    (quadraticMap c)^[i] c = (quadraticMap c)^[j] c ↔
    (quadraticMap d)^[i] d = (quadraticMap d)^[j] d := by
  have nr {a b : ℂ} (ha : CriticalAccess a b) : NoReturn a := by
    obtain ⟨hx,hu,hl,n,k,hk,he⟩ := ha
    exact (critical_boundary hx hu hl hk he).2
  rcases i with _|i <;> rcases j with _|j
  · simp
  · exact iff_of_false (nr h _ (by omega) |>.symm) (nr g _ (by omega) |>.symm)
  · exact iff_of_false (nr h _ (by omega)) (nr g _ (by omega))
  have he := landing_kneading h.2.1 g.2.1 h.parameter g.parameter h.nonroot g.nonroot hf
  rw [h.orbit_iff (by omega) (by omega),g.orbit_iff (by omega) (by omega),he]

/-- The same polynomial relation applies to every such point of the
fiber, even if the supplied accesses have different angle periods. -/
theorem CriticalAccess.finite (h : CriticalAccess c u) :
    {d ∈ periodicFiber c | ∃ v, CriticalAccess d v}.Finite := by
  have hh := h
  obtain ⟨hm,hu,hl,i,k,hk,he⟩ := hh
  refine (critical_finite (show i < i+k by omega)).subset ?_
  rintro d ⟨hd,v,hv⟩
  exact (h.same_clock hv hd _ _).mp (critical_relation hm hu hl he)

theorem CriticalAccess.isolated (h : CriticalAccess c u) :
    ∀ᶠ d in 𝓝 c, d ∈ periodicFiber c → (∃ v, CriticalAccess d v) → d = c := by
  have hK : IsClosed ({d ∈ periodicFiber c | ∃ v, CriticalAccess d v} \ {c}) := h.finite.sdiff.isClosed
  filter_upwards [hK.isOpen_compl.mem_nhds (fun h => h.2 (mem_singleton c))] with d hd
  exact fun hf hv => Classical.byContradiction fun he => hd ⟨⟨hf,hv⟩,he⟩

end LeanLibrary.Schleicher
