module

public import LeanLibrary.ComplexDynamics.Tuning.FiberContinuation

/-! Finiteness of **every** straightening fiber. An accumulating sequence
would force the identities defining the fiber to hold on an open disk.
Compactness then rules out even a single accumulation point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {μ : ℂ → ℂ → ℂ} {a b t z : ℂ} {R r C : ℝ} {U : Set ℂ}
  {p q : ℝ≥0∞} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet

variable {f b₀ e : ℂ → ℂ} {A : Set ℂ}

variable {G H : ℂ ≃ₜ ℂ} {g u v l : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {E K V : Set ℂ} {x y d : ℂ}

variable {B D J : Set ℂ} {F P : ℂ → ℂ} {L Q : ℂ ≃ₜ ℂ}

variable {n : ℕ} {c : ℂ}

variable {Z : ℂ → ℂ → ℂ} {φ : ℂ → ℂ}

variable {S W : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.PolynomialLikeReturn

variable {M : ℂ → ℂ ≃ₜ ℂ}

open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.MandelbrotConnected
open LeanLibrary.ReturnLocus LeanLibrary.FiniteFrontierTests LeanLibrary.FiniteReturnFrontier
open LeanLibrary.MarkedWake LeanLibrary.WakePeriods LeanLibrary.MilnorGeometry
open LeanLibrary.SatelliteNesting LeanLibrary.TrappedReturn LeanLibrary.MovingReturnBoundary
variable {α β : ℝ} {w : ℂ} {m : ℕ}

theorem accumulating_open (hw : WakeData α β m w) (hc : StraightensTo α β m w c d)
    (ha : ∃ᶠ t in 𝓝[≠] c, StraightensTo α β m w t d) :
    ∀ᶠ t in 𝓝 c, StraightensTo α β m w t d := by
  have hd := hc.target hw
  have hn : c ≠ w := by
    intro he
    obtain ⟨t,ht,ht'⟩ := frequently_nhdsWithin_iff.mp ha |>.exists
    exact ht' ((ht.cusp.mp (hc.cusp.mpr he)).trans he.symm)
  obtain ⟨_,hr,y,U,D,V,N,H,hH⟩ := hc.resolve_left fun hh => hn hh.1
  have ho := (((return_locus_iff hw).mp hr).resolve_left hn).1
  have hk := (N.tests hw ho).1.mp hr
  obtain ⟨g,A,B,U',x,φ,h⟩ := regular_collar N.restriction.1 ((differentiable_quadraticMap c).iterate _)
  rw [N.thick.exactSet] at h
  obtain ⟨r,W,M,Z,rpos,hT⟩ := h.tests hH hd
  have hW := trapped_upper N hT.openCore (by rw [N.thick.exactSet]; exact hT.inside)
  have he : ∃ᶠ t in 𝓝[≠] c,
      Matches ((quadraticMap c)^[m+1]) ((quadraticMap t)^[m+1]) A (M t) (Z t) ∧ M t c = t := by
    refine (ha.and_eventually ((hW.and (eventually_ne_nhds hn)).and
      (eventually_mem_nhds_iff.mpr (ball_mem_nhds c rpos)) |>.filter_mono nhdsWithin_le_nhds)).mono ?_
    rintro t ⟨ht,⟨hW',htw⟩,htb⟩
    obtain ⟨_,htr,_,_,_,_,N',H',hH'⟩ := ht.resolve_left fun hh => htw hh.1
    obtain ⟨hm,G,G',hg,hg',he⟩ := hT.necessary t (mem_of_mem_nhds htb) _ H' hH' (hW' N'.marked)
    have ho' := (((return_locus_iff hw).mp htr).resolve_left htw).1
    have hk' := (N'.tests hw ho').1.mp htr
    refine ⟨hm,G'.injective ?_⟩
    rw [he,value_normalization N.thick hk hg.topological,
      value_normalization N'.thick hk' hg'.topological]
  have hall := hT.continue isOpen_ball isPreconnected_ball (mem_ball_self rpos) he
  have hmb : ball c r ⊆ mandelbrotSet := fun t ht =>
    marked_parameter (Nat.succ_pos m) hH.compact hk hT.core (hall t ht).1 (hall t ht).2
  have hi := disk_in_return hw rpos hmb (ha.mono fun _ hh => hh.source hw)
  filter_upwards [hW,eventually_ne_nhds hn,ball_mem_nhds c rpos] with t hW' htw htb
  obtain ⟨b,hb,hb'⟩ := exists_parameter hw (hi htb)
  obtain ⟨_,_,y',U'',D',V',N',H',hH'⟩ := hb'.resolve_left fun hh => htw hh.1
  exact Or.inr ⟨htw,hi htb,y',U'',D',V',N',_,
    hT.sufficient hH htb hH' hb (hW' N'.marked) (hall t htb).1⟩

theorem finite_if_accumulating_open (hk : IsCompact K)
    (ha : ∀ c ∈ K, (∃ᶠ t in 𝓝[≠] c, t ∈ K) → K ∈ 𝓝 c) : K.Finite := by
  have hop (z : ℂ) (hz : ∃ᶠ t in 𝓝[≠] z, t ∈ K) : z ∈ interior K :=
    mem_interior_iff_mem_nhds.mpr (ha z (hk.isClosed.mem_of_frequently_of_tendsto hz
      (show Tendsto id (𝓝[≠] z) (𝓝 z) from nhdsWithin_le_nhds)) hz)
  have hcl : IsClosed (interior K) := by
    apply isClosed_of_closure_subset
    intro z hz
    by_contra hn
    apply hn
    exact hop z (frequently_nhdsWithin_iff.mpr
      ((mem_closure_iff_frequently.mp hz).mono fun y hy =>
        ⟨interior_subset hy,fun he => hn ((show y = z from he) ▸ hy)⟩))
  by_contra hi
  obtain ⟨c,_,hc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hk Subset.rfl
  have hu := (show IsClopen (interior K) from ⟨hcl,isOpen_interior⟩).eq_univ
    ⟨c,hop c (accPt_iff_frequently_nhdsNE.mp hc)⟩
  exact (hk.of_isClosed_subset hcl interior_subset).ne_univ hu

end Variation

open LeanLibrary.MarkedWake LeanLibrary.WakePeriods LeanLibrary.ReturnLocus
variable {α β : ℝ} {w c d : ℂ} {m : ℕ}

/-- No restriction on the target, its orbit, the area of its Julia set,
or its position relative to the hyperbolic locus. No uniform bound on
the cardinality and no surjectivity are asserted here. -/
theorem finite_straightening_fiber (hw : WakeData α β m w) (d : ℂ) :
    {c | StraightensTo α β m w c d}.Finite := by
  have hk : IsCompact {c | StraightensTo α β m w c d} :=
    (return_locus_compact hw).1.of_isClosed_subset
      ((full_graph_compact hw).isClosed.preimage
        (show Continuous (fun c : ℂ => (c,d)) from continuous_id.prodMk continuous_const))
      fun c h => StraightensTo.source h hw
  exact Variation.finite_if_accumulating_open hk fun _ hc => Variation.accumulating_open hw hc

end LeanLibrary.Tuning
