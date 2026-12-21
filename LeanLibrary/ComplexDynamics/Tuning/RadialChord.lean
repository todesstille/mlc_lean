module

public import LeanLibrary.ComplexDynamics.Tuning.RadialEnd

/-! Comparing a logarithm of secants with principal logarithms along the two arms. -/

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

def chordChange (E : ℂ → ℂ) (z w : ℂ) :=
  Complex.log (1-E w/E z) - Complex.log (1-w/z)

theorem ChordLog.swap (h : ChordLog E L) : ChordLog E (L ∘ Prod.swap) := by
  refine ⟨h.cont.comp (by fun_prop) (fun _ hp => ⟨hp.2.1,hp.1,hp.2.2.symm⟩),?_⟩
  intro p hp
  rw [comp_apply,h.identity _ ⟨hp.2.1,hp.1,hp.2.2.symm⟩]
  simp only [chordRatio,Prod.fst_swap,Prod.snd_swap]
  rw [← neg_sub p.1 p.2,← neg_sub (E p.1) (E p.2),neg_div_neg_eq]

theorem ChordLog.slide (h : ChordLog E L) (hd : DirectDisk E) {p : unitInterval → ℂ}
    (hp : Continuous p) (h0 : p 0 = 0) (hi : ∀ t, p t ∈ unitBall) (hz : z ∈ unitBall)
    (hn : z ≠ 0) (hn' : E z ≠ 0)
    (h1 : ∀ t, 1-p t/z ∈ slitPlane) (h2 : ∀ t, 1-E (p t)/E z ∈ slitPlane) :
    L (z,p 1) = L (z,0) + chordChange E z (p 1) := by
  have hm (t : unitInterval) : (z,p t) ∈ diskPairs := by
    refine ⟨hz,hi t,fun he => slitPlane_ne_zero (h1 t) ?_⟩
    change z = p t at he
    rw [← he,div_self hn,sub_self]
  have hc : Continuous (fun t => L (z,p t)) :=
    h.cont.comp_continuous (continuous_const.prodMk hp) hm
  have hf : Continuous (fun t => L (z,0) + chordChange E z (p t)) := by
    have hh := hd.cont.comp_continuous hp hi
    exact continuous_const.add (((continuous_const.sub (hh.div_const _)).clog h2).sub
      ((continuous_const.sub (hp.div_const _)).clog h1))
  refine congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq hc hf ?_ 0 ?_) 1
  · funext t
    apply Subtype.ext
    change Complex.exp (L (z,p t)) = Complex.exp (L (z,0) + _)
    rw [h.identity _ (hm t),Complex.exp_add,
      h.identity _ ⟨hz,mem_ball_self one_pos,hn⟩,chordChange,Complex.exp_sub,
      Complex.exp_log (slitPlane_ne_zero (h2 t)),Complex.exp_log (slitPlane_ne_zero (h1 t))]
    simp only [chordRatio,hd.center,sub_zero]
    have hn0 : z ≠ p t := (hm t).2.2
    rw [one_sub_div hn',one_sub_div hn]
    field_simp
  · simp [chordChange,h0,hd.center]

theorem ChordLog.arm (h : ChordLog E L) (hd : DirectDisk E)
    (ha : RadialEnd E u x) (hb : RadialEnd E v y) (hu : v ≠ u) (hx : y ≠ x) :
    ∀ᶠ r in 𝓝[≠] (1 : unitInterval), L (radiusArg u r,radiusArg v r) =
      L (radiusArg u r,0) + chordChange E (radiusArg u r) (radiusArg v r) := by
  filter_upwards [self_mem_nhdsWithin,ha.slit hb hd.cont hd.maps hx,
    (identity_end ha.source).slit (identity_end hb.source) continuousOn_id (mapsTo_id _) hu]
    with r hr hs ht
  have hn (s : unitInterval) : r*s ≠ 1 :=
    (unitInterval.mul_le_left.trans_lt (lt_of_le_of_ne (show r ≤ 1 from r.property.2) hr)).ne
  simpa only [mul_one] using h.slide hd (p := fun s => radiusArg v (r*s))
    ((radius_ends v).2.2.comp (continuous_const.mul continuous_id))
    (by rw [mul_zero,(radius_ends v).1])
    (fun s => radius_inside (hn s) (radius_norm hb.source _))
    (radius_inside hr (radius_norm ha.source _)) ht.1 hs.1
    (fun s => ht.2 _ (hn s)) (fun s => hs.2 _ (hn s))

end LeanLibrary.Tuning
