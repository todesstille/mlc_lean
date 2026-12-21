module

public import LeanLibrary.ComplexDynamics.Surgery.Presentation
public import LeanLibrary.ComplexDynamics.PolynomialLikeReturn.Defs
public import LeanLibrary.ComplexDynamics.ProperDiskMap.Result

/-! Fullness of compact sublevels and a connectedness test using a compact set joining the zeros. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.ReturnFilledSet
variable {A B D : Set ℂ} {X : Exterior A} {Y : Exterior B} {d : ℕ} {q : ℂ → ℂ}
  {M r s t : ℝ} {σ : ℝ → ℝ} {z : ℂ}

open LeanLibrary.ProperDiskMap LeanLibrary.PolynomialLikeReturn
variable {U V K : Set ℂ} {y : ℂ}

theorem low_full (h : ProperToDisk D f) (hs : IsSimplyConnected D) (hr : r < 1) :
    IsConnected (lowSet D f r)ᶜ := by
  let K := lowSet D f r
  have hc : IsCompact K := h.compact r hr
  have hk : K ⊆ D := fun _ h => h.1
  have hu := (filledHull_mono hk).trans (hs.filledHull_subset h.domain)
  have he : filledHull K = K := by
    refine Subset.antisymm (fun z hz => ⟨hu hz,?_⟩) subset_filledHull
    by_cases hn : z ∈ K
    · exact hn.2
    have hh : closure (filledHull K \ K) ⊆ D :=
      (hc.isClosed.isClosed_filledHull.closure_subset_iff.mpr sdiff_subset).trans hu
    exact Complex.norm_le_of_forall_mem_frontier_norm_le
      ((isBounded_filledHull.mpr hc.isBounded).subset sdiff_subset)
      ((h.analytic.differentiableOn.mono hh).diffContOnCl)
      (fun _ hw => (hc.isClosed.frontier_filledHull_sdiff_subset hw).2)
      (subset_closure ⟨hz,hn⟩)
  have hconn := isConnected_compl_filledHull LeanLibrary.FullPlaneDomains.plane_rank hc.isBounded
  rwa [he] at hconn

theorem low_hits_zero (h : ProperToDisk D f) (ho : IsOpen U)
    (hc : IsCompact (lowSet D f r ∩ U)) (hne : (lowSet D f r ∩ U).Nonempty) :
    ∃ z ∈ lowSet D f r ∩ U, f z = 0 := by
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hne
    (h.analytic.continuousOn.norm.mono (show lowSet D f r ∩ U ⊆ D from fun _ h => h.1.1))
  refine ⟨z,hz,?_⟩
  by_contra hn
  have he : f z ∈ closure (ball (0:ℂ) ‖f z‖) := by
    rw [closure_ball _ (norm_pos_iff.mpr hn).ne']
    exact mem_closedBall_zero_iff.mpr le_rfl
  have hi := open_on_domain h inter_subset_left (h.domain.inter ho)
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := mem_closure_iff.mp he _ hi ⟨z,⟨hz.1.1,hz.2⟩,rfl⟩
  have hl := mem_ball_zero_iff.mp hw'
  exact hl.not_ge (hm (show w ∈ lowSet D f r ∩ U from
    ⟨⟨hw.1,hl.le.trans hz.1.2⟩,hw.2⟩))

theorem low_connected (h : ProperToDisk D f) (hr : r < 1)
    (hc : IsConnected K) (hk : K ⊆ lowSet D f r) (hz : ∀ z ∈ D, f z = 0 → z ∈ K) :
    IsConnected (lowSet D f r) := by
  let S := lowSet D f r
  have he {U V : Set ℂ} (hu : IsOpen U) (hv : IsOpen V) (hs : S ⊆ U ∪ V)
      (hd : S ∩ (U ∩ V) = ∅) (hK : K ⊆ U) : S ⊆ U := by
    have hh : S ∩ V = S ∩ Uᶜ := by
      ext z
      refine ⟨fun h => ⟨h.1,fun h' => ?_⟩,fun h => ⟨h.1,(hs h.1).resolve_left h.2⟩⟩
      exact (show z ∈ (∅ : Set ℂ) from hd ▸ (show z ∈ S ∩ (U ∩ V) from ⟨h.1,h',h.2⟩)).elim
    intro z hmem
    by_contra hn
    obtain ⟨w,hw,hw'⟩ := low_hits_zero (r:=r) h hv
      (by rw [show lowSet D f r ∩ V = S ∩ Uᶜ from hh]
          exact (h.compact r hr).inter_right hu.isClosed_compl)
      ⟨z,hmem,(hs hmem).resolve_left hn⟩
    exact (show w ∈ S ∩ Uᶜ from hh ▸ (show w ∈ S ∩ V from hw)).2 (hK (hz _ hw.1.1 hw'))
  refine ⟨hc.nonempty.mono hk,isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro U V hu hv hs hd
  have hd' : K ∩ (U ∩ V) = ∅ := eq_empty_of_subset_empty
    ((inter_subset_inter hk (Subset.refl _)).trans (le_of_eq hd))
  rcases isPreconnected_iff_subset_of_disjoint.mp hc.isPreconnected U V hu hv (hk.trans hs) hd' with h|h
  · exact Or.inl (he hu hv hs hd h)
  · exact Or.inr (he hv hu (by rwa [union_comm]) (by rwa [inter_comm V]) h)

end LeanLibrary.Surgery
