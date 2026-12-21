module

public import LeanLibrary.ComplexDynamics.OppositeLanding.Identify

/-! OppositeLanding — Pocket. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OppositeLanding

open Complex Function Set Filter Metric Topology
open scoped ComplexConjugate
open LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
open LeanLibrary.CanonicalRays LeanLibrary.CanonicalFixedMarks
open LeanLibrary.QuadrantMotion LeanLibrary.QuadrantDisks
open LeanLibrary.BackwardProgress LeanLibrary.ZeroRayTurns LeanLibrary.FirstPhaseGeometry
open LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk LeanLibrary.FirstPhaseDisks
variable {α : ℚ} {a c w u z β : ℂ} {P Q L X σ : ℝ} {G : ℂ → ℂ}

def pocket (α : ℚ) (z : ℂ) : Set ℂ := {w | -w ∈ OrientedRayDisk.inside α z deep}

theorem deep_pos : 0 < deep := by
  have hh : 34 ≤ border := le_max_right _ _
  unfold deep buffer
  linarith

theorem region_open (h : Shape a σ) (L : ℝ) : IsOpen (region a σ L) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hn := norm_pos_iff.mp (h.pos.trans_le (sep h hw.1))
  have hd : ContinuousAt (depth a) w := by
    unfold depth disk
    exact continuousAt_const.sub (((continuousAt_id.sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) hn).norm)
  exact inter_mem (continuous_im.continuousAt.preimage_mem_nhds (Iio_mem_nhds hw.1))
    (hd.preimage_mem_nhds (Ioi_mem_nhds hw.2))

theorem open_pocket (h : Geometry (beta α z) (face α c) P Q) : IsOpen (pocket α z) :=
  (region_open h.actual.win.shape deep).preimage ((face_continuous α).comp continuous_neg)

theorem convex_pocket (h : Geometry (beta α z) (face α c) P Q) : Convex ℝ (pocket α z) := by
  intro x hx y hy d e hd he hh
  have he' : face α (-(d • x + e • y)) = d • face α (-x)+e • face α (-y) := by
    unfold face
    split <;> simp [Complex.real_smul,add_comm]
  rw [pocket,mem_ofPred_eq,OrientedRayDisk.inside,mem_preimage,he']
  exact QuadrantDisks.convex h.actual.win.shape deep_pos hx hy hd he hh

theorem contains (h : Geometry (beta α z) (face α c) P Q)
    (hl : deep*(-(beta α z).im) < 1) : -(1-z) ∈ pocket α z := by
  rw [pocket,mem_ofPred_eq,neg_neg,OrientedRayDisk.inside,mem_preimage]
  change beta α z ∈ region _ _ _
  have hp := h.actual.win.shape.pos
  exact ⟨by linarith,by simpa [depth,disk] using hl⟩

theorem target_of_free (h : Geometry (beta α z) (face α c) P Q)
    (hl : deep*(-(beta α z).im) < 1)
    (hf : Disjoint (excluded α z) (orbitClosure c c)) :
    LeanLibrary.RegularPullbacks.Target c (pocket α z) id := by
  refine ⟨open_pocket h,(convex_pocket h).isSimplyConnected ⟨_,contains h hl⟩,
    fun _ _ => analyticAt_id,injOn_id _,?_⟩
  intro w hw n he
  exact disjoint_left.mp hf (show w ∈ excluded α z from Or.inr hw)
    (subset_closure ⟨n,he.symm⟩)

theorem misses (hf : Disjoint (excluded α z) (orbitClosure c u)) (m : ℕ) :
    ∀ w ∈ pocket α z, w ≠ (quadraticMap c)^[m] u := by
  intro w hw he
  exact disjoint_left.mp hf (show w ∈ excluded α z from Or.inr hw)
    (subset_closure ⟨m,he.symm⟩)

end LeanLibrary.OppositeLanding
