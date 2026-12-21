module

public import LeanLibrary.ComplexDynamics.Tuning.Transition

/-! Parameter rigidity for quasiconformal conjugacies of quadratic germs on their filled sets. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.ExteriorLogarithm
open Polynomial LeanLibrary.ExternalUniformization LeanLibrary.MilnorGeometry
open LeanLibrary.MarkedStraightening LeanLibrary.DirectMotion LeanLibrary.CanonicalRays
open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

variable {c d t : ℂ} {n : ℕ}

theorem compare_solution (hg : PlaneQC G) (hc : c ∈ mandelbrotSet)
    (he : Straightens (quadraticMap c) (filled c) d G)
    (hk : k < 1) (hd : Data (coefficient (filled c) G) k R) (hp : 2 ≤ p)
    (hs : Solution (coefficient (filled c) G) p H u v) :
    centered H c = d ∧ EqOn (centered H) G (filled c) := by
  let F := centered H
  let J := F.symm.trans G
  let e := F c
  have hh := center_plane (plane_of_solution hs hd hk hp)
  have ht := solution_transition hg hk hd hp hs (filled_compact c)
  have hf : Semiconj F (quadraticMap c) (quadraticMap e) :=
    (conjugacy_preserves hg he).conjugacy (measurable_coefficient (filled_compact c) _) hs hp hk hd
  have hi := centered_filled hf
  have hj : Straightens (quadraticMap e) (F '' filled c) d J := by
    constructor
    · rw [image_image,show (fun z => J (F z)) = ⇑G from funext fun _ => by simp [J],he.filled_image]
    · obtain ⟨U,hu,hk',h⟩ := he.conjugates
      refine ⟨F '' U,F.isOpenMap _ hu,image_mono hk',?_⟩
      rintro _ ⟨z,hz,rfl⟩
      rw [← hf z]
      simpa only [J,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using h z hz
  have hid := identity_chart (P:=quadraticPoly e) (natDegree_quadraticPoly _).ge
  obtain ⟨g,hg'⟩ := exterior_chart hc
  have hconn := (connected_filled hg').image _ F.continuous.continuousOn
  have hdir := direct_transition hh hg (critical_filled hc)
  have hzero := mem_image_of_mem F (critical_filled hc)
  change TraceOn (F '' filled c) J at ht
  change DirectAt J (F '' filled c) (F 0) at hdir
  rw [hi] at hj hconn ht hdir hzero
  have hq : (fun z => (quadraticPoly e).eval z) = quadraticMap e :=
    funext fun z => eval_quadraticPoly e z
  have hchart := chart_of_straightens hj
  rw [← hq] at hchart
  obtain ⟨a,b,hab,heq⟩ := unique_of_anchor le_rfl (natDegree_quadraticPoly e)
    (natDegree_quadraticPoly d) hconn hid.toChart hchart hid.trace ht hid.inverseQC
    hzero (hid.positive _ hzero) hdir
  obtain ⟨hcd,rfl,rfl⟩ := quadratic_affine hab
  refine ⟨hcd,?_⟩
  intro z hz
  have hJ : J (F z) = 1 * F z + 0 := heq _ (hi ▸ mem_image_of_mem F hz)
  simpa only [J,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,one_mul,add_zero] using hJ.symm

/-- A deformation identified by the given germ at the other end of the disk.
No conformality on the filled set is assumed. -/
theorem conjugacy_disk (hg : PlaneQC G) (hc : c ∈ mandelbrotSet)
    (he : Straightens (quadraticMap c) (filled c) d G) :
    ∃ A, Deformation c (coefficient (filled c) G) A ∧ moved c A 1 = d ∧
      EqOn (centered (A 1)) G (filled c) := by
  obtain ⟨k,hk,R,hd,_⟩ := coefficient_data hg (filled_compact c)
  obtain ⟨A,hA⟩ := deformation hk hd (measurable_coefficient (filled_compact c) _)
    (conjugacy_preserves hg he)
  obtain ⟨_,_,_,hp,hs⟩ := (hA.data 1 (by simp)).2.1
  rw [one_smul] at hs
  exact ⟨A,hA,compare_solution hg hc he hk hd hp hs⟩

/-- At every boundary parameter, even on a putative positive area Julia
set, the quadratic parameter is rigid under a plane QC map that conjugates
only on a neighborhood of the filled set. -/
theorem boundary_rigidity (hc : c ∈ frontier mandelbrotSet) (hg : PlaneQC G)
    (he : Straightens (quadraticMap c) (filled c) d G) : c = d := by
  obtain ⟨A,hA,h1,_⟩ := conjugacy_disk hg (isClosed_mandelbrotSet.closure_eq ▸ hc.1) he
  exact (hA.boundary hc).symm.trans h1

/-- At an attracting parameter it is enough to match complex structure
near one point of the attracting cycle. -/
theorem attracting_rigidity (ha : Attracts n c x) (hg : PlaneQC G)
    (he : Straightens (quadraticMap c) (filled c) d G)
    (ho : AnalyticAt ℂ (⇑G) x) : c = d := by
  have hc := interior_subset (locus_interior n (show c ∈ locus n from ⟨x,ha⟩))
  obtain ⟨A,hA,h1,_⟩ := conjugacy_disk hg hc he
  have hz : ∀ᶠ z in 𝓝 x, coefficient (filled c) G z = 0 := by
    filter_upwards [ho.eventually_analyticAt] with z hz
    by_cases hm : z ∈ filled c
    · simp [coefficient,hm,second_zero hz.differentiableAt]
    · simp [coefficient,hm]
  exact (hA.hyperbolic ha hz).symm.trans h1

end LeanLibrary.Tuning
