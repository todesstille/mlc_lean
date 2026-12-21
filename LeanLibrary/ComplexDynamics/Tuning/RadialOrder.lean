module

public import LeanLibrary.ComplexDynamics.Tuning.RadialChord

/-! The signed cyclic order of three radial limits under an oriented disk embedding. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.HybridRigidity LeanLibrary.DirectMotion
open LeanLibrary.RayReciprocity LeanLibrary.KernelEdges LeanLibrary.ClosedRay
open LeanLibrary.PositiveOrientation LeanLibrary.RayOrder LeanLibrary.DynamicalRays
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.ExternalEscape LeanLibrary.CanonicalRays LeanLibrary.Surgery Bornology
variable {E : ℂ → ℂ} {L : ℂ × ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

def radialGap (E : ℂ → ℂ) (u v : ℂ) (r : unitInterval) : ℝ :=
  (chordChange E (radiusArg v r) (radiusArg u r)).im -
    (chordChange E (radiusArg u r) (radiusArg v r)).im

def endTurn (L : ℂ × ℂ → ℂ) (u : ℂ) (r : unitInterval) :=
  (L (radiusArg u r,0)).im + (L (0,radiusArg u r)).im

theorem ChordLog.turn (h : ChordLog E L) (hd : DirectDisk E)
    (ha : RadialEnd E u x) (hb : RadialEnd E v y) (hu : u ≠ v) (hx : x ≠ y) :
    ∀ᶠ r in 𝓝[≠] (1 : unitInterval),
      2 * radialGap E u v r = endTurn L u r - endTurn L v r := by
  filter_upwards [h.arm hd ha hb hu.symm hx.symm,h.swap.arm hd hb ha hu hx,
    h.arm hd hb ha hu hx,h.swap.arm hd ha hb hu.symm hx.symm] with r h1 h2 h3 h4
  have he := congrArg Complex.im (h1.symm.trans h2)
  have he' := congrArg Complex.im (h3.symm.trans h4)
  simp only [add_im,comp_apply,Prod.swap_prod_mk] at he he'
  unfold radialGap endTurn
  linarith

theorem RadialEnd.change (ha : RadialEnd E u x) (hb : RadialEnd E v y)
    (hu : u ≠ v) (hx : x ≠ y) :
    Tendsto (fun r => chordChange E (radiusArg v r) (radiusArg u r))
      (𝓝[≠] (1 : unitInterval)) (𝓝 (edgeLog x y 1 - edgeLog u v 1)) := by
  have hs {u v : ℂ} (h1 : ‖u‖ = 1) (h2 : ‖v‖ = 1) (h3 : u ≠ v) :
      1-u/v ∈ slitPlane := by
    refine Or.inl ?_
    simpa only [edgeFactor,(radius_ends u).2.1] using edge_real h1 h2 h3 1
  have ht := (tendsto_const_nhds.sub (ha.limit.div hb.limit
    (norm_ne_zero_iff.mp (hb.target.trans_ne one_ne_zero)))).clog (hs ha.target hb.target hx)
  have ht' := (tendsto_const_nhds.sub ((identity_end ha.source).limit.div
    (identity_end hb.source).limit (norm_ne_zero_iff.mp (hb.source.trans_ne one_ne_zero)))).clog
      (hs ha.source hb.source hu)
  simp only [edgeLog,edgeFactor,(radius_ends x).2.1,(radius_ends u).2.1]
  exact ht.sub ht'

theorem RadialEnd.gap (ha : RadialEnd E u x) (hb : RadialEnd E v y)
    (hu : u ≠ v) (hx : x ≠ y) :
    Tendsto (radialGap E u v) (𝓝[≠] (1 : unitInterval)) (𝓝 (angularGap x y - angularGap u v)) := by
  have hh := ((continuous_im.tendsto _).comp (ha.change hb hu hx)).sub
    ((continuous_im.tendsto _).comp (hb.change ha hu.symm hx.symm))
  simp only [sub_im] at hh
  rw [angularGap,angularGap,sub_sub_sub_comm]
  exact hh

def cyclicSum (u v w : ℂ) := angularGap u v + angularGap v w + angularGap w u

theorem DirectDisk.cyclic_order (h : DirectDisk E)
    (ha : RadialEnd E u x) (hb : RadialEnd E v y) (hc : RadialEnd E w z)
    (hu : u ≠ v) (hv : v ≠ w) (hw : w ≠ u) (hx : x ≠ y) (hy : y ≠ z) (hz : z ≠ x) :
    cyclicSum x y z = cyclicSum u v w := by
  obtain ⟨L,hl⟩ := h.chord_log
  have hh := ((ha.gap hb hu hx).add (hb.gap hc hv hy)).add (hc.gap ha hw hz)
  have he := tendsto_nhds_unique hh (b := 0) (tendsto_const_nhds.congr' (by
    filter_upwards [hl.turn h ha hb hu hx,hl.turn h hb hc hv hy,hl.turn h hc ha hw hz]
      with r h1 h2 h3
    linarith))
  unfold cyclicSum
  linarith

end LeanLibrary.Tuning
