module

public import LeanLibrary.ComplexDynamics.CubicClosure.Region

/-! Existence, regularity and a uniform modulus of continuity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CubicClosure

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

theorem covered (hu : u ∈ half) : u ∈ cover '' closedRegion := by
  let K := closedBall (0:ℂ) (‖u‖+3) ∩ closedRegion
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right closed_region
  have hc : u ∈ closure (cover '' K) := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    let δ := min (ε/2) (1/2)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hε' : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ' : δ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
    have hp : 0 < (u + δ).re := by
      rw [add_re,ofReal_re];exact add_pos_of_nonneg_of_pos hu hδ
    obtain ⟨hv,he⟩ := interior_solution hp
    refine ⟨_,⟨_,⟨mem_closedBall_zero_iff.mpr ?_,hv⟩,he⟩,?_⟩
    · have h := bounded_preimage (solve (u + δ))
      rw [he] at h
      have hb := norm_add_le u (δ : ℂ)
      rw [Complex.norm_real,Real.norm_of_nonneg hδ.le] at hb
      linarith
    · simpa [dist_eq_norm,abs_of_pos hδ] using hε'
  rw [(hK.image (show Continuous cover by unfold cover;fun_prop)).isClosed.closure_eq] at hc
  exact Set.image_mono inter_subset_right hc

def principal (u : ℂ) := invFunOn cover closedRegion u

theorem principal_spec (hu : u ∈ half) :
    principal u ∈ closedRegion ∧ cover (principal u) = u :=
  invFunOn_pos (covered hu)

theorem principal_unique (hv : v ∈ closedRegion) (he : cover v = u) : principal u = v :=
  he ▸ (injective.leftInvOn_invFunOn hv : principal (cover v) = v)

theorem principal_analytic (hu : 0 < u.re) : AnalyticAt ℂ principal u := by
  apply (inverse_analytic _ (show u ∈ base from Or.inl hu)).congr
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hu)] with z hz
  exact (principal_unique (interior_solution hz).1 (interior_solution hz).2).symm

theorem principal_chord (hu : u ∈ half) (hv : v ∈ half) :
    ‖principal u - principal v‖^3 ≤ 2*‖u-v‖ := by
  have h := chord (principal_spec hu).1 (principal_spec hv).1
  rwa [(principal_spec hu).2,(principal_spec hv).2] at h

theorem principal_continuous : ContinuousOn principal half := by
  intro u hu
  refine Metric.continuousWithinAt_iff.mpr fun ε hε =>
    ⟨ε^3/2,by positivity,fun v hv h => ?_⟩
  rw [dist_eq_norm] at h ⊢
  by_contra! h'
  linarith [principal_chord hv hu,pow_le_pow_left₀ hε.le h' 3]

end LeanLibrary.CubicClosure
