module

public import LeanLibrary.ComplexDynamics.Tuning.FamilyContinuity
public import LeanLibrary.ComplexDynamics.Tuning.BoundaryDomain
public import LeanLibrary.ComplexDynamics.Tuning.WakeAction

/-! The boundary of a marked copy and the target boundary. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {a b t z : ℂ} {r : ℝ} {U : Set ℂ}

open LeanLibrary.ReturnFilledSet
variable {G : ℂ ≃ₜ ℂ} {v : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {K V : Set ℂ} {y d : ℂ}
variable {D : Set ℂ} {P : ℂ → ℂ}
variable {n : ℕ} {c : ℂ}
variable {S : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.PolynomialLikeReturn
variable {M : ℂ → ℂ ≃ₜ ℂ}

open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.MandelbrotConnected
open LeanLibrary.ReturnLocus LeanLibrary.FiniteFrontierTests LeanLibrary.FiniteReturnFrontier
open LeanLibrary.MarkedWake LeanLibrary.WakePeriods LeanLibrary.MilnorGeometry
open LeanLibrary.SatelliteNesting LeanLibrary.TrappedReturn LeanLibrary.MovingReturnBoundary
variable {α β : ℝ} {w : ℂ} {m : ℕ}

open LeanLibrary.RepellingDisk LeanLibrary.ClosedReturnMap LeanLibrary.ReturnMembership
open LeanLibrary.BoundaryExtension LeanLibrary.ClosedWake LeanLibrary.WakeBoundary
open LeanLibrary.WindowTransport LeanLibrary.QuadraticContact

open LeanLibrary.ParameterHeight LeanLibrary.CriticalCoordinate LeanLibrary.ParameterContinuity
open LeanLibrary.HighPotential LeanLibrary.HighUniformization LeanLibrary.MandelbrotUniformization
open LeanLibrary.HighRayError LeanLibrary.ParameterRays LeanLibrary.HighSeriesLimit
open LeanLibrary.HighContraction LeanLibrary.HighStability LeanLibrary.HighInjectivity
open LeanLibrary.HighRayLevels LeanLibrary.UpperRayContinuity
open LeanLibrary.ScaledDisk LeanLibrary.ScaledIteration LeanLibrary.NoIsolatedTips
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ExternalApproximants

open LeanLibrary.ParabolicRoots

/-- Local straightening into the entire parameter plane. In addition
to continuity and the prescribed values, the inverse image of M is
exactly the marked copy on this neighborhood. -/
theorem local_extension (hw : WakeData α β m w) (hc : c ∈ returnLocus α β m w) (hne : c ≠ w) :
    ∃ (S : Set ℂ) (σ : ℂ → ℂ), IsOpen S ∧ c ∈ S ∧ ContinuousOn σ S ∧
      (∀ t ∈ S, σ t ∈ mandelbrotSet ↔ t ∈ returnLocus α β m w) ∧
      ∀ t ∈ S, ∀ b, StraightensTo α β m w t b → σ t = b := by
  obtain ⟨S,σ,_,_,_,_,_,_,_,_,_,_,hs,h⟩ := local_parameter_family hw hc hne
  exact ⟨S,σ,h.domain,hs,h.continuous hw,h.test,
    fun t ht b hb => (h.agrees t ht (hb.source hw)).unique hw hb⟩

theorem interior_orbits (hc : c ∈ interior mandelbrotSet) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 c, ∀ n : ℕ, dist ((quadraticMap t)^[n] t) ((quadraticMap c)^[n] c) < ε := by
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have bound (a) (ha : a ∈ ball c r) (n : ℕ) : ‖(quadraticMap a)^[n] a‖ ≤ 2 := by
    have hm := mem_mandelbrotSet_iff.mp (hi ha)
    have h₀ : a ∈ filled a := by
      simpa [quadraticMap] using (filled_iter_iff a 0 1).mpr hm
    exact radius_two (hi ha) ((filled_iter_iff a a n).mpr h₀)
  have hh : ContinuousAt (fun t => 4 / r * dist t c) c := by fun_prop
  filter_upwards [ball_mem_nhds c hr,hh.eventually (eventually_lt_nhds
    (show 4 / r * dist c c < ε by simpa using hε))] with t ht he
  intro n
  have ha := moving_iterate (U:=ball c r) differentiableOn_id n
  refine lt_of_le_of_lt (Complex.dist_le_div_mul_dist_of_mapsTo_ball ha ?_ ht) he
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le_of_le (bound _ hz n) (bound _ (mem_ball_self hr) n)).trans (by norm_num)

end Variation

open LeanLibrary.MarkedWake LeanLibrary.ReturnLocus LeanLibrary.MilnorGeometry
open LeanLibrary.SatelliteNesting LeanLibrary.TrappedReturn LeanLibrary.ReturnFilledSet
open LeanLibrary.ParabolicRoots Variation
variable {α β : ℝ} {w c d : ℂ} {m : ℕ} {S : Set ℂ}

/-- The fixed-window test promotes every interior parameter of M
in the marked copy to an interior parameter of that copy. -/
theorem return_interior (hw : WakeData α β m w) :
    interior (returnLocus α β m w) = returnLocus α β m w ∩ interior mandelbrotSet := by
  refine Subset.antisymm (subset_inter interior_subset
    (interior_mono (fun _ hz => ((return_locus_compact hw).2.1 hz).1))) ?_
  rintro c ⟨hc,hm⟩
  have hn : c ≠ w := fun h => (vertex_frontier hw).2 (h ▸ hm)
  obtain ⟨ho,y,U,D,V,G,_⟩ := ((return_locus_iff hw).mp hc).resolve_left hn
  have hi : trapped c (m+1) U ⊆ D := by
    rw [← G.thick.exactSet]
    exact fun _ hz => hz 0
  obtain ⟨K,hk,hI,hD⟩ := exists_compact_between (trapped_compact c (m+1) U)
    G.thick.factor.source hi
  obtain ⟨ε,hε,hb⟩ := (trapped_compact c (m+1) U).exists_thickening_subset_open
    isOpen_interior hI
  have hh := (G.tests hw ho).1.mp hc
  rw [← G.thick.exactSet] at hh
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [fixed_window_test G hw ho hk hD hI,interior_orbits hm hε] with t h he
  apply h.mpr
  intro i
  have hci : ((quadraticMap c)^[m+1])^[i] c ∈ trapped c (m+1) U := by
    rw [← G.thick.exactSet]
    exact stays_shift hh i
  exact interior_subset (hb (mem_thickening_iff.mpr ⟨_,hci,by rw [← iterate_mul,← iterate_mul]; exact he _⟩))

theorem return_frontier (hw : WakeData α β m w) :
    frontier (returnLocus α β m w) = returnLocus α β m w ∩ frontier mandelbrotSet := by
  rw [(return_locus_compact hw).1.isClosed.frontier_eq,return_interior hw,
    isClosed_mandelbrotSet.frontier_eq]
  ext c
  simp only [Set.mem_sdiff,mem_inter_iff]
  have hi : c ∈ returnLocus α β m w → c ∈ mandelbrotSet :=
    fun h => ((return_locus_compact hw).2.1 h).1
  tauto

/-- This includes any hypothetical nonhyperbolic interior component. -/
theorem whole_interior_component (hw : WakeData α β m w)
    (hs : IsPreconnected S) (hi : S ⊆ interior mandelbrotSet)
    (hh : (S ∩ returnLocus α β m w).Nonempty) : S ⊆ interior (returnLocus α β m w) := by
  have he := return_interior hw
  apply hs.subset_left_of_subset_union (v:=(returnLocus α β m w)ᶜ)
    isOpen_interior (return_locus_compact hw).1.isClosed.isOpen_compl
    (disjoint_left.mpr fun _ ht hv => hv (interior_subset ht))
  · intro c hc
    exact or_iff_not_imp_right.mpr fun hn => he.symm ▸
      show c ∈ returnLocus α β m w ∩ interior mandelbrotSet from ⟨not_not.mp hn,hi hc⟩
  · rw [he]
    exact hh.imp fun _ h => ⟨h.1,h.2,hi h.1⟩

/-- All lifts of an interior target are interior points of the copy. -/
theorem StraightensTo.interior_source (h : StraightensTo α β m w c d)
    (hw : WakeData α β m w) (hd : d ∈ interior mandelbrotSet) :
    c ∈ interior (returnLocus α β m w) := by
  have hn : c ≠ w := by
    intro he
    have hh := h.unique hw (Or.inl ⟨he,rfl⟩)
    exact (root_enters_frontier cusp_formal).2 (hh ▸ hd)
  obtain ⟨S,σ,ho,hc,hσ,ht,he⟩ := local_extension hw (h.source hw) hn
  rw [← he c hc d h] at hd
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ho.mem_nhds hc,(hσ.continuousAt (ho.mem_nhds hc)).eventually
    (mem_interior_iff_mem_nhds.mp hd)] with t ht' hm using (ht _ ht').mp hm

theorem StraightensTo.frontier_target (h : StraightensTo α β m w c d)
    (hw : WakeData α β m w) (hc : c ∈ frontier mandelbrotSet) :
    d ∈ frontier mandelbrotSet :=
  ⟨subset_closure (h.target hw),fun hd => hc.2
    ((return_interior hw ▸ h.interior_source hw hd :
      c ∈ returnLocus α β m w ∩ interior mandelbrotSet).2)⟩

/-- The restriction to the boundary is onto, and every lift of every
boundary-source parameter has boundary target. Injectivity is separate. -/
theorem frontier_image (hw : WakeData α β m w) :
    {d | ∃ c ∈ frontier (returnLocus α β m w), StraightensTo α β m w c d} =
      frontier mandelbrotSet := by
  rw [return_frontier hw]
  ext d
  constructor
  · rintro ⟨c,⟨_,hc⟩,he⟩
    exact he.frontier_target hw hc
  intro hd
  let P : Root := ⟨w,m+1,(root_portrait hw).1⟩
  obtain ⟨c,hc,he⟩ := P.frontier_lift hd
  have hh := (P.wake_action hw).mp he
  exact ⟨c,⟨hh.source hw,hc⟩,hh⟩

end LeanLibrary.Tuning
