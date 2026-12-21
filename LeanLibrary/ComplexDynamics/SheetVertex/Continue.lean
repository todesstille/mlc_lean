module

public import LeanLibrary.ComplexDynamics.SheetVertex.Metric

/-! Continuous return to the physical critical point from both sides of the endpoint. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetVertex

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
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

/-- The two sheet points at the boundary have the same physical limit. -/
def Vertex (g G : ℂ → ℂ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ u ∈ X,
    ‖u^2-criticalValue‖ < δ → ‖g u ^ 2 - G criticalValue‖ < ε

theorem vertex_quad : Vertex stepQ quadratic := by
  intro ε hε
  refine ⟨ε^2,by positivity,?_⟩
  intro u hu hh
  rw [← sq_lt_sq₀ (norm_nonneg _) hε.le]
  exact (quadratic_metric hu).trans_lt hh

theorem vertex_cubic (hφ : IsNormalizer φ) : Vertex (step φ) (φ ∘ cubic) := by
  intro ε hε
  have ha := (hφ.differentiableOn.analyticOnNhd domain_open _ source_mem).continuousAt
  obtain ⟨η,hη,hh⟩ := Metric.continuousAt_iff.mp ha ε hε
  refine ⟨η^2/3,by positivity,?_⟩
  intro u hu hs
  rw [step_sq _ hu,comp_apply,cubic_value,← dist_eq_norm]
  apply hh
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) hη.le]
  linarith [cubic_metric hu]

structure Charts (f : ℂ → ℂ) (S : Set ℂ) (A j g G H : ℂ → ℂ) : Prop
    extends Data f S A j g G H where
  vertex : Vertex g G

theorem charts (hf : Based f S) : ∃ A j g G H, Charts f S A j g G H := by
  obtain ⟨A,j,ha,hj,hs,hp⟩ := parabolic_strip hf.base
  rcases hf with ⟨rfl,rfl⟩|⟨φ,hφ,rfl⟩
  · exact ⟨A,j,_,_,_,⟨quad_pair,ha,hj,hs,hp⟩,vertex_quad⟩
  · exact ⟨A,j,_,_,_,⟨cubic_pair hφ,ha,hj,hs,hp⟩,vertex_cubic hφ.normal⟩

def line (j G : ℂ → ℂ) (w : ℂ) := G (physical j w)
def side (j G : ℂ → ℂ) (s : ℂ) (w : ℂ) := s * CriticalPair.up (line j G w)

/-- This definition also sets the value at the missing endpoint of the
principal block. -/
def next (j g G : ℂ → ℂ) (s : ℂ) (w : ℂ) :=
  if w = 2 then G criticalValue else g (side j G s w) ^ 2

def Sign (s : ℂ) := s = 1 ∨ s = -1

variable (d : Charts f S A j g G H)

theorem side_sq (hs : Sign s) (j G : ℂ → ℂ) (w : ℂ) : side j G s w ^ 2 = line j G w := by
  unfold side
  rcases hs with rfl|rfl <;> simp [up_sq]

include d in
theorem Charts.side_mem (hs : Sign s) (hw : w ∈ rectangle) (hn : w ≠ 2) : side j G s w ∈ X := by
  unfold side line
  rcases hs with rfl|rfl
  · rw [one_mul]; exact (d.toData.principal hw hn).1
  · rw [neg_one_mul]; exact (d.toData.principal hw hn).2

include d in
theorem Charts.line_continuous : ContinuousOn (line j G) rectangle :=
  (firstOn d.inverse.first.toPrincipal).comp d.toData.continuous (fun _ hw => d.toData.band hw)

include d in
theorem Charts.joined (hs : Sign s) : ContinuousOn (next j g G s) rectangle := by
  intro w hw
  by_cases hn : w = 2
  · subst w
    have he : line j G 2 = criticalValue := d.toData.principal_vertex
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hl⟩ := d.vertex ε hε
    obtain ⟨η,hη,hq⟩ := Metric.continuousWithinAt_iff.mp (d.line_continuous _ hw) δ hδ
    refine ⟨η,hη,?_⟩
    intro z hz h
    by_cases hn : z = 2
    · simpa [hn] using hε
    rw [next,ite_eq_right hn,next,ite_eq_left rfl,dist_eq_norm]
    apply hl _ (d.side_mem hs hz hn)
    rw [side_sq hs,← he,← dist_eq_norm]
    exact hq hz h
  have hc : ContinuousOn (side j G s) rectangle :=
    continuousOn_const.mul d.toData.principal_continuous
  have hd := (d.inverse.branch.analytic _ (d.side_mem hs hw hn)).continuousAt
  have ha := hd.comp_continuousWithinAt (hc w hw)
  have he : next j g G s =ᶠ[𝓝[rectangle] w] fun z => g (side j G s z) ^ 2 := by
    filter_upwards [eventually_ne_nhds hn |>.filter_mono nhdsWithin_le_nhds] with z hz
    exact ite_eq_right hz
  exact (ha.pow 2).congr_of_eventuallyEq he (ite_eq_right hn)

include d in
theorem Charts.pulled (hs : Sign s) (hw : w ∈ rectangle) :
    Pulled f S (line j G w) (next j g G s w) ∧ double (next j g G s w) := by
  by_cases hn : w = 2
  · subst w
    have he : line j G 2 = criticalValue := d.toData.principal_vertex
    have hp : Pulled f S (line j G 2) (next j g G s 2) := by
      rw [he,next,ite_eq_left rfl];exact d.inverse.left _ mark_mem
    exact ⟨hp,d.toData.restart hw (d.inverse.left _ (d.toData.band hw)) hp⟩
  rw [next,ite_eq_right hn]
  exact d.toData.return_step hw (d.side_mem hs hw hn) (side_sq hs j G w)

end LeanLibrary.SheetVertex
