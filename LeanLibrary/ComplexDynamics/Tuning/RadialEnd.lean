module

public import LeanLibrary.ComplexDynamics.Tuning.DiskSecant

/-! Uniform avoidance of the logarithm cut near two distinct radial limits. -/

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

structure RadialEnd (E : ℂ → ℂ) (u x : ℂ) : Prop where
  source : ‖u‖ = 1
  target : ‖x‖ = 1
  limit : Tendsto (E ∘ radiusArg u) (𝓝[≠] (1 : unitInterval)) (𝓝 x)

theorem identity_end (hu : ‖u‖ = 1) : RadialEnd id u u := by
  refine ⟨hu,hu,?_⟩
  have hh := ((radius_ends u).2.2.tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := ({1}ᶜ : Set unitInterval)))
  rwa [(radius_ends u).2.1] at hh

theorem slit_uniform {S : Set ℂ} (hk : IsCompact S) (hx : ‖x‖ = 1)
    (hs : ∀ z ∈ S, ‖z‖ ≤ 1 ∧ z ≠ x) :
    ∀ᶠ w in 𝓝 x, w ≠ 0 ∧ ∀ z ∈ S, 1-z/w ∈ slitPlane := by
  let T := {p : ℂ × ℂ | p.1 ≠ 0 ∧ 1-p.2/p.1 ∈ slitPlane}
  have ho : IsOpen T := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have hf : ContinuousAt (fun q : ℂ × ℂ => 1-q.2/q.1) p :=
      continuousAt_const.sub (continuousAt_snd.div continuousAt_fst hp.1)
    exact inter_mem (continuousAt_fst.preimage_mem_nhds (eventually_ne_nhds hp.1))
      (hf.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hp.2))
  have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hi : ({x} : Set ℂ) ×ˢ S ⊆ T := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    obtain rfl : z = x := hz
    have hh := real_strict (w := w/z) (by rw [norm_div,hx,div_one]; exact (hs _ hw).1)
      (fun he => (hs _ hw).2 ((div_eq_one_iff_eq hn).mp he))
    exact ⟨hn,Or.inl (by simp [sub_pos.mpr hh])⟩
  obtain ⟨U,V,hU,_,hu,hv,he⟩ := generalized_tube_lemma isCompact_singleton hk ho hi
  filter_upwards [hU.mem_nhds (hu (mem_singleton x)),eventually_ne_nhds hn] with w hw hw'
  exact ⟨hw',fun z hz => (he (show (w,z) ∈ U ×ˢ V from ⟨hw,hv hz⟩)).2⟩

theorem RadialEnd.slit (h : RadialEnd E u x) (h' : RadialEnd E v y)
    (hc : ContinuousOn E unitBall) (hm : MapsTo E unitBall unitBall) (hn : y ≠ x) :
    ∀ᶠ r in 𝓝[≠] (1 : unitInterval), E (radiusArg u r) ≠ 0 ∧
      ∀ s : unitInterval, s ≠ 1 → 1-E (radiusArg v s)/E (radiusArg u r) ∈ slitPlane := by
  classical
  let p := Function.update (E ∘ radiusArg v) 1 y
  have hp : Continuous p := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    by_cases hs : s = 1
    · subst s; exact continuousAt_update_same.mpr h'.limit
    have hq := (hc _ (radius_inside hs (radius_norm h'.source s))).continuousAt
      (isOpen_ball.mem_nhds (radius_inside hs (radius_norm h'.source s)))
    apply (hq.comp (x := s) (radius_ends v).2.2.continuousAt).congr
    filter_upwards [eventually_ne_nhds hs] with t ht using (update_of_ne ht _ _).symm
  have hi : ∀ z ∈ range p, ‖z‖ ≤ 1 ∧ z ≠ x := by
    rintro _ ⟨s,rfl⟩
    by_cases hs : s = 1
    · subst s; simpa [p] using And.intro h'.target.le hn
    have hh := mem_ball_zero_iff.mp (hm (radius_inside hs (radius_norm h'.source s)))
    rw [show p s = E (radiusArg v s) from update_of_ne hs _ _]
    exact ⟨hh.le,fun he => hh.ne ((congrArg norm he).trans h.target)⟩
  filter_upwards [h.limit.eventually (slit_uniform (isCompact_range hp) h.target hi)] with r hr
  refine ⟨hr.1,fun s hs => ?_⟩
  simpa only [p,update_of_ne hs,comp_apply] using hr.2 _ (mem_range_self s)

end LeanLibrary.Tuning
