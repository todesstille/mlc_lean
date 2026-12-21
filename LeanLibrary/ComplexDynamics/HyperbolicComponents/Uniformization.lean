module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Parameter
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Attracting
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Unicity
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Cyclic
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Selection
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Persistence
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Translation
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Separation
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Bounds
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Joint
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Reduction
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Limit
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.ProjectionClosure
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Compact
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Fibers
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Subtype
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Local
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Restriction
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Proper
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Finite
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Covering
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Disk
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Lift
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Sheet
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Retraction
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Component
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.HolomorphicInverse
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Center
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Interior
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Boundary
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Cluster
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.BoundaryValue
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Iterate
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.ReturnBranch
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.ShortBranch
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.PeriodDrop
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.CompactGraph

/-!
# Uniformization of the interior of a quadratic hyperbolic component

This is the open disk part of Milnor's Theorem 6.5 in *Periodic Orbits,
External Rays and the Mandelbrot Set*. The period is the exact attracting
period. We work directly in the parameter plane and use marked points
to prove properness. The boundary statements concern limiting pairs only.
-/

public section
noncomputable section

namespace LeanLibrary.HyperbolicComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

variable {p q : ℕ} {c z b l : ℂ}

private theorem unique_orbit {w : ℂ} (hz : Attracts p c z) (hw : Attracts q c w) :
    ∃ j < p, w = (quadraticMap c)^[j] z :=
  eq_iterate_of_isAttractingPeriodicPt_quadraticMap (paper_attracting hz) (paper_attracting hw)

theorem mu_eq (h : Attracts p c z) : mu p c = value p (c,z) :=
  mu_selected h (fun _ hw => same_value h (unique_orbit h hw))

private theorem branch_data (hc : c ∈ locus p) :
    locus p ∈ 𝓝 c ∧ AnalyticAt ℂ (mu p) c ∧ deriv (mu p) c ≠ 0 := by
  obtain ⟨a, h⟩ := hc
  have hval : family c p 0 = (quadraticMap c)^[p] := by simp [family]
  have hfix : family c p 0 a = a := by rw [hval, ← h.period, iterate_minimalPeriod]
  have hlt : ‖deriv ((quadraticMap c)^[p]) a‖ < 1 := h.attracting
  have hne : deriv ((quadraticMap c)^[p]) a ≠ 1 := by
    intro he
    simp [he] at hlt
  obtain ⟨x, hx, _⟩ := Satellite.fixed_branch (analytic_family c p (0,a)) hfix (by rwa [hval])
  have hd : deriv (multiplier c p x) 0 ≠ 0 := by
    by_cases h0 : deriv ((quadraticMap c)^[p]) a = 0
    · exact PrimitiveParameter.center_deriv_ne_zero h.pos h.period h0 hx
    · exact multiplier_deriv_ne_zero h.pos h.period h0 hne hlt.le hx
  have ha : AnalyticAt ℂ (multiplier c p x) 0 := by
    have he : multiplier c p x = Satellite.old (family c p) x 1 := by
      funext t
      simp [multiplier, Satellite.old]
    rw [he]
    exact Satellite.analytic_old (analytic_family c p (0,a)) hx 1
  apply translate_local ha hd
  filter_upwards [attracting_branch h hx ha (PrimitiveParameter.exact_period_near h.pos h.period)]
    with t ht
  exact ⟨⟨x t, ht⟩, mu_eq ht⟩

theorem locus_open (p : ℕ) : IsOpen (locus p) :=
  isOpen_iff_mem_nhds.mpr (fun _ hc => (branch_data hc).1)

theorem multiplier_regular (hc : c ∈ locus p) :
    AnalyticAt ℂ (mu p) c ∧ deriv (mu p) c ≠ 0 := (branch_data hc).2

theorem locus_interior (p : ℕ) : locus p ⊆ interior mandelbrotSet :=
  inside_mandelbrot (locus_open p) (fun _ _ h => paper_attracting h)

private theorem pair_bounds (hp : 0 < p) {K : Set ℂ} (hK : K ⊆ disk) :
    ∀ w ∈ marked p K, ‖w.1‖ ≤ 2 ∧ ‖w.2‖ ≤ 2 := by
  intro w hw
  have ha : Attracts p w.1 w.2 := ⟨hp, hw.1, by
    simpa only [disk, mem_ball, dist_zero_right, Prod.mk.eta] using hK hw.2⟩
  exact marked_bounds ha (mem_mandelbrotSet_of_isAttractingPeriodicPt (paper_attracting ha))

private theorem stay_period (hp : 0 < p) (hc : c ∈ closure (locus p))
    (hf : (quadraticMap c)^[p] z = z) (hv : ‖value p (c,z)‖ < 1) : Attracts p c z := by
  have h := attracts_minimal hp hf hv
  have he := period_separation hc (show c ∈ locus (minimalPeriod (quadraticMap c) z) from ⟨z,h⟩)
    (locus_open _) (fun _ _ _ a b => same_period a b (unique_orbit a b))
  exact ⟨hp, he.symm, hv⟩

/-- A compact multiplier set strictly inside the disk cannot lose exact period. -/
theorem marked_compact (hp : 0 < p) {K : Set ℂ} (hk : IsCompact K) (hK : K ⊆ disk) :
    IsCompact (marked p K) := by
  apply compact_marked (pair_bounds hp hK)
  intro w hw
  obtain ⟨hf, hv⟩ := joint_continuity p
  obtain ⟨he, hval⟩ := marked_limit hk.isClosed hf hv hw
  have hlt : ‖value p w‖ < 1 := by simpa [disk] using hK hval
  exact ⟨(stay_period hp (parameter_limit hp hK hw) he hlt).period, hval⟩

private theorem local_projection (p : ℕ) : IsLocalHomeomorph (projection p) :=
  projection_local (locus_open p) (regular_local (fun _ hx => (multiplier_regular hx).1)
    (fun _ hx => (multiplier_regular hx).2))

theorem proper_projection (hp : 0 < p) : IsProperMap (projection p) := by
  apply projection_proper (local_projection p).continuous _ subtype_preimage
  intro K hk hK
  rw [← project_marked hp hK (fun _ _ h => mu_eq h)]
  exact (marked_compact hp hk hK).image continuous_fst

theorem multiplier_covering (hp : 0 < p) : IsCoveringMap (projection p) := by
  have h := proper_projection hp
  exact covering_of_finite (local_projection p) h.isClosedMap (finite_fiber (local_projection p) h)

/-- Each connected component is one sheet over the full disk. -/
theorem component_bijection (hp : 0 < p) (hc : c ∈ locus p) :
    BijOn (mu p) (region p c) disk := by
  have cov := multiplier_covering hp
  obtain ⟨hs, hl⟩ := disk_topology
  obtain ⟨s, hcont, hx, he⟩ := disk_section cov hs hl ⟨c,hc⟩
  exact component_bijective hc he (section_image hs hcont hx) (section_left cov hcont hx he)

/-- Open-disk uniformization by the multiplier, including the center. -/
theorem uniformization (hp : 0 < p) (hc : c ∈ locus p) :
    ∃ g : ℂ → ℂ, Uniformizes p (region p c) g := by
  have h := component_bijection hp hc
  have ho : IsOpen (region p c) := (locus_open p).connectedComponentIn
  have hs : region p c ⊆ locus p := connectedComponentIn_subset _ _
  have ha : AnalyticOnNhd ℂ (mu p) (region p c) := fun _ hx => (multiplier_regular (hs hx)).1
  have hd : ∀ z ∈ region p c, deriv (mu p) z ≠ 0 := fun _ hx => (multiplier_regular (hs hx)).2
  obtain ⟨hl, hr⟩ := h.invOn_invFunOn
  have hg := h.surjOn.mapsTo_invFunOn
  obtain ⟨hi, hdi⟩ := analytic_inverse ho ha hd hg hl hr
  exact ⟨_, ho, hs, h.mapsTo, hg, hl, hr, ha, hi, hd, hdi⟩

/-- The center is the unique parameter in this component where zero has exact period p. -/
theorem unique_center (hp : 0 < p) (hc : c ∈ locus p) :
    ∃! a : ℂ, a ∈ region p c ∧ minimalPeriod (quadraticMap a) (0 : ℂ) = p := by
  have h := component_bijection hp hc
  have hz : (0 : ℂ) ∈ disk := by simp [disk]
  obtain ⟨a, ha, ha0⟩ := h.surjOn hz
  have hs : region p c ⊆ locus p := connectedComponentIn_subset _ _
  have iff0 (x : ℂ) (hx : x ∈ region p c) := critical_center hp (hs hx) (fun _ hw => mu_eq hw)
  refine ⟨a, ⟨ha, (iff0 _ ha).mp ha0⟩, ?_⟩
  rintro y ⟨hy, hp'⟩
  exact h.injOn hy ha (((iff0 _ hy).mpr hp').trans ha0.symm)

theorem region_compact (p : ℕ) (c : ℂ) :
    IsCompact (closure (region p c)) ∧ closure (region p c) ⊆ mandelbrotSet :=
  bounded_graph ((locus_interior p).trans interior_subset)

/-- A drop in period requires multiplier one for the full p-return. -/
theorem no_period_drop (hp : 0 < p) (hw : (c,z) ∈ closure (marked p disk))
    (hf : (quadraticMap c)^[p] z = z) (hn : value p (c,z) ≠ 1) :
    minimalPeriod (quadraticMap c) z = p := by
  have hfix : IsPeriodicPt (quadraticMap c) p z := hf
  let d := minimalPeriod (quadraticMap c) z
  have hd : 0 < d := hfix.minimalPeriod_pos hp
  have hdvd : d ∣ p := hfix.minimalPeriod_dvd
  have hy : (quadraticMap c)^[d] z = z := iterate_minimalPeriod
  have hs : value d (c,z) ≠ 1 := by
    intro he
    apply hn
    rw [(period_power hd hdvd hy).2, he, one_pow]
  obtain ⟨x, _, _, _, hu⟩ := return_branch hf hn
  obtain ⟨y, hcont, hz, he, _⟩ := return_branch hy hs
  exact equal_period_of_nearby_return hd (hfix.minimalPeriod_le hp) hw
    (short_branch hdvd hu hcont hz he)

/-- Every cluster value of the multiplier at a boundary point is neutral.
This statement does not assume or assert uniqueness of the cluster value. -/
theorem boundary_cluster (hp : 0 < p) (hc : c ∈ frontier (region p b))
    (hl : (c,l) ∈ closure ((fun x => (x,mu p x)) '' region p b)) :
    ‖l‖ = 1 ∧ ∃ z, (quadraticMap c)^[p] z = z ∧ value p (c,z) = l ∧
      (l ≠ 1 → minimalPeriod (quadraticMap c) z = p) := by
  obtain ⟨z, hw, hv⟩ := lift_cluster (pair_bounds hp (K := disk) subset_rfl)
    (fun _ _ h => mu_eq h) (joint_continuity p).2 hl
  have hsub : marked p disk ⊆ marked p (closedBall 0 1) :=
    fun w h => ⟨h.1, ball_subset_closedBall h.2⟩
  obtain ⟨hf, hk⟩ := marked_limit isClosed_closedBall (joint_continuity p).1
    (joint_continuity p).2 (closure_mono hsub hw)
  have hn : ‖value p (c,z)‖ ≤ 1 := by simpa [mem_closedBall] using hk
  obtain ⟨hc', hout⟩ := boundary_outside (locus_open p) hc
  refine ⟨?_, z, hf, hv, fun hn' => no_period_drop hp hw hf (by rwa [hv])⟩
  rw [← hv]
  exact le_antisymm hn (le_of_not_gt (fun hlt => hout ⟨z, stay_period hp hc' hf hlt⟩))

theorem boundary_orbit (hp : 0 < p) (hc : c ∈ frontier (region p b)) :
    ∃ z, (quadraticMap c)^[p] z = z ∧ ‖value p (c,z)‖ = 1 ∧
      (value p (c,z) ≠ 1 → minimalPeriod (quadraticMap c) z = p) := by
  have hs : region p b ⊆ locus p := connectedComponentIn_subset _ _
  obtain ⟨l, hl⟩ := boundary_value (region_compact p b).1 (fun _ hx => mu_mem p (hs hx)) hc.1
  obtain ⟨hn, z, hf, hv, hd⟩ := boundary_cluster hp hc hl
  exact ⟨z, hf, hv.symm ▸ hn, fun h => hd (by rwa [← hv])⟩

end LeanLibrary.HyperbolicComponents
