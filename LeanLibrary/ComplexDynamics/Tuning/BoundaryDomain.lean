module

public import LeanLibrary.ComplexDynamics.Tuning.UniqueDomain

/-! A simultaneous tuning action on a dense Gδ in the Mandelbrot boundary. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedWake LeanLibrary.ParabolicRoots LeanLibrary.FiniteExceptions
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MilnorUniformization
open CriticalRay
namespace Root

variable {P Q : Root} {x y z : ℂ} {n : ℕ} {S : Set ℂ}

theorem on_edge {D : Set ℂ} (hD : IsComponent n D)
    (hy : y ∈ frontier mandelbrotSet) (hc : y ∈ closure D) : y ∈ frontier D := by
  refine ⟨hc,fun hi => ?_⟩
  obtain ⟨a,_,rfl⟩ := hD
  exact hy.2 (locus_interior n (connectedComponentIn_subset _ a (interior_subset hi)))

theorem contact_order {D K : Set ℂ} {q : ℕ} (hD : IsComponent n D)
    (hK : IsComponent q K) (hq : n < q) (hc : y ∈ closure D ∩ closure K) : Parabolic q y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hg,_,_,_,_,_,he,_⟩ := contact_of_intersection hD hK hq hc
  obtain ⟨a,ha,_⟩ := unique_root hK
  rw [← he,root_chart_value ha hg]
  exact ha.2.2

theorem component_edges {D : Set ℂ} (hD : IsComponent n D) :
    frontier D ⊆ closure (range point) := by
  rw [← dense_contacts hD]
  apply closure_mono
  rintro c ⟨hc,q,hq,K,hK,hc'⟩
  exact ⟨⟨c,q,contact_order hD hK hq ⟨hc,hc'⟩⟩,rfl⟩

/-- The density of centers near the boundary and the density of
satellite contacts on each component give density of roots in the boundary. -/
theorem closure_roots : closure (range point) = frontier mandelbrotSet := by
  refine subset_antisymm (closure_minimal ?_ isClosed_frontier) ?_
  · rintro _ ⟨P,rfl⟩
    exact root_enters_frontier P.parabolic
  intro y hy
  rw [← closure_closure]
  apply mem_closure_iff_nhds.mpr
  intro T ht
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨a,ha,_,D,hD,ha'⟩ := mem_closure_iff_nhds.mp
    (frontier_component_limit hy) _ (ball_mem_nhds y hr)
  by_cases hh : y ∈ closure D
  · exact ⟨y,hr' (mem_ball_self hr),component_edges hD (on_edge hD hy hh)⟩
  by_contra hn
  have hn' (z : ℂ) (hz : z ∈ ball y r) (hc : z ∈ closure D) : z ∈ interior D := by
    by_contra h
    exact hn ⟨z,hr' hz,component_edges hD ⟨hc,h⟩⟩
  have hi : ball y r ⊆ interior D ∪ (closure D)ᶜ := by
    intro z hz
    exact or_iff_not_imp_right.mpr fun h => hn' z hz (not_not.mp h)
  obtain ⟨z,_,hz,hz'⟩ := (isConnected_ball hr).isPreconnected _ _
    isOpen_interior isClosed_closure.isOpen_compl hi
    ⟨a,ha,hn' a ha ha'⟩ ⟨y,mem_ball_self hr,hh⟩
  exact hz' (subset_closure (interior_subset hz))

/-- Every boundary parameter has a boundary lift for every factor. -/
theorem frontier_lift (P : Root) (hy : y ∈ frontier mandelbrotSet) :
    ∃ x ∈ frontier mandelbrotSet, P.Acts x y := by
  by_cases h : P = cusp
  · subst P
    exact ⟨y,hy,cusp_acts.mpr rfl⟩
  let G := {p : ℂ × ℂ | P.Acts p.1 p.2}
  have hk : IsCompact G := compact_graph_of_ne_cusp h
  have hi : range point ⊆ Prod.snd '' (G ∩ (Prod.fst ⁻¹' frontier mandelbrotSet)) := by
    rintro _ ⟨Q,rfl⟩
    exact ⟨((P.tune Q).point,Q.point),⟨P.acts_point Q,root_enters_frontier
      (P.tune Q).parabolic⟩,rfl⟩
  rw [← closure_roots] at hy
  obtain ⟨⟨x,y⟩,⟨hx,hx'⟩,rfl⟩ := closure_minimal hi
    ((hk.inter_right (isClosed_frontier.preimage continuous_fst)).image continuous_snd).isClosed hy
  exact ⟨x,hx',hx⟩

/-- The same domain works for all roots and all finite compositions. -/
def boundaryDomain := frontier mandelbrotSet ∩ uniqueDomain

theorem boundary_gdelta : IsGδ boundaryDomain := isClosed_frontier.isGδ.inter domain_gdelta

theorem roots_subset : range point ⊆ boundaryDomain := by
  rintro _ ⟨P,rfl⟩
  exact ⟨root_enters_frontier P.parabolic,components_in_domain P.point_mem⟩

theorem boundary_dense : closure boundaryDomain = frontier mandelbrotSet :=
  subset_antisymm (closure_minimal inter_subset_left isClosed_frontier)
    (closure_roots ▸ closure_mono roots_subset)

theorem boundary_invariant (hy : y ∈ boundaryDomain) (hx : P.Acts x y) :
    x ∈ boundaryDomain := by
  obtain ⟨z,hz,hz'⟩ := P.frontier_lift hy.1
  exact ⟨(P.domain_unique hy.2).unique hz' hx ▸ hz,domain_invariant hy.2 hx⟩

theorem boundary_homeomorphism {a b : ℝ} {m : ℕ} {w : ℂ} (hw : WakeData a b m w) :
    ∃ T : boundaryDomain ≃ₜ overSet a b m w boundaryDomain,
      ∀ d, ∀ c : ℂ, (T d : ℂ) = c ↔ StraightensTo a b m w c d := by
  apply singleton_tuning hw
  intro d hd
  let R : Root := ⟨w,m+1,(LeanLibrary.SatelliteNesting.root_portrait hw).1⟩
  have hh := R.domain_unique hd.2
  simp_rw [R.wake_action (show WakeData a b m R.point from hw)] at hh
  exact hh

/-- Composition holds in both directions. No restriction is imposed
on the source x or on the intermediate lift. -/
theorem boundary_composition (P Q : Root) (hy : y ∈ boundaryDomain) (x : ℂ) :
    (P.tune Q).Acts x y ↔ ∃ z, P.Acts x z ∧ Q.Acts z y :=
  domain_action P Q hy.2 x

end Root

end LeanLibrary.Tuning
