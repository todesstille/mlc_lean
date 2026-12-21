module

public import LeanLibrary.ComplexDynamics.Tuning.SlowOrbit

/-! The lifted displacement along one path and its straightened image. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding LeanLibrary.RayReturn LeanLibrary.CanonicalRays
open LeanLibrary.RayOmission LeanLibrary.RayTestDisk LeanLibrary.DiskOmission
open LeanLibrary.FundamentalRayArc LeanLibrary.ExteriorCollar
open LeanLibrary.ClosedRay LeanLibrary.RayExceptions LeanLibrary.RayPersistence

variable {g B : ℂ → ℂ} {c x u v z w : ℂ} {D t r s ε : ℝ} {i j k n m N : ℕ}

open LeanLibrary.QuadraticRigidity LeanLibrary.ExteriorRescaling LeanLibrary.ExteriorCluster
open LeanLibrary.PeriodicLanding LeanLibrary.RepellingDisk
variable {p q : ℕ} {a : ℂ} {Z U : ℕ → ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.JuliaExpansion

variable {A : ℂ} {δ : ℝ} {Y : ℕ → ℂ}
open LeanLibrary.HyperbolicComponents
variable {H : ℂ ≃ₜ ℂ} {l F G : ℂ → ℂ} {d b : ℂ}

private theorem log_limit_right {L : ℝ → ℂ}
    (ht : Tendsto (Complex.exp ∘ L) (𝓝[>] 0) (𝓝 a))
    (hc : ∀ᶠ t in 𝓝[>] 0, ContinuousAt L t) (ha : a ≠ 0) :
    ∃ b : ℂ, Tendsto L (𝓝[>] 0) (𝓝 b) := by
  have he := ht.div_const a
  rw [div_self ha] at he
  obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hc.and (he.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)))
  let J := Ioo 0 r
  let R (t) := Complex.log (Complex.exp (L t) / a)
  have hc' : ContinuousOn L J := continuousOn_of_forall_continuousAt fun _ hz => (hs hz).1
  have hg : ContinuousOn R J :=
    ContinuousOn.clog ((continuous_exp.comp_continuousOn hc').div_const a)
      (fun z hz => (hs hz).2)
  obtain ⟨t,ht'⟩ := nonempty_Ioo.mpr (show 0 < r from hr)
  have h₁ (z) : Complex.exp (R z) = Complex.exp (L z) / a :=
    Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _) ha)
  have h₂ : Complex.exp (L t - R t) = a := by
    rw [Complex.exp_sub,h₁,div_div_cancel₀ (Complex.exp_ne_zero _)]
  have heq : EqOn L (fun z => R z + (L t - R t)) J := by
    refine VanishingArgument.arc_log_unique isPreconnected_Ioo ht' hc'
      (hg.add continuousOn_const) (fun z _ => ?_) (by ring)
    rw [Complex.exp_add,h₂,h₁,div_mul_cancel₀ _ ha]
  have htg : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have hh := (continuousAt_clog one_mem_slitPlane).tendsto.comp he
    rw [Complex.log_one] at hh
    exact hh
  have ht'' := htg.add_const (L t - R t)
  rw [zero_add] at ht''
  exact ⟨_,ht''.congr' (eventually_of_mem (Ioo_mem_nhdsGT hr) fun _ hz => (heq hz).symm)⟩

private theorem log_along_path {γ : ℝ → ℂ} (h : ExteriorChart c g) (hb : diskLog g x B)
    (ho : MapsTo γ (Ioi 0) (outside c)) (hc : ContinuousOn γ (Ioi 0)) :
    ContinuousOn (B ∘ diskCoord g ∘ γ) (Ioi 0) ∧
    ∀ t : ℝ, 0 < t → Complex.exp (B (diskCoord g (γ t))) =
      (γ t-x) * diskCoord g (γ t) := by
  refine ⟨hb.1.comp ((coord_analytic h).continuousOn.comp hc ho)
    (fun _ ht => (coord_maps h (ho ht)).1),fun _ ht => ?_⟩
  rw [hb.2 _ (coord_maps h (ho ht)),(inverse_on h).2 (ho ht)]

/-- A single continuous path fixes the integral ambiguity of the
logarithmic lift. No comparison of independently chosen branches is used. -/
theorem ray_offset {γ : ℝ → ℂ} (h : ExteriorChart c g) (hd : ExteriorChart d G)
    (hx : x ∈ filled c) (hb : diskLog g x B) (hf : diskLog G (H x) F)
    (hr : 0 < r) (hl : LogAt H l x r)
    (ho : MapsTo γ (Ioi 0) (outside c)) (ho' : MapsTo (H ∘ γ) (Ioi 0) (outside d))
    (hc : ContinuousOn γ (Ioi 0)) (ht : Tendsto γ (𝓝[>] 0) (𝓝 x))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu' : Tendsto (diskCoord g ∘ γ) (𝓝[>] 0) (𝓝 u))
    (hv' : Tendsto (diskCoord G ∘ H ∘ γ) (𝓝[>] 0) (𝓝 v)) :
    ∃ R : ℝ, ∀ᶠ t in 𝓝[>] 0,
      ‖l (γ t)‖ ≤ R + ‖B (diskCoord g (γ t))‖ + ‖F (diskCoord G (H (γ t)))‖ := by
  obtain ⟨h₁,e₁⟩ := log_along_path h hb ho hc
  obtain ⟨h₂,e₂⟩ := log_along_path hd hf ho' (H.continuous.comp_continuousOn hc)
  let L (t : ℝ) := l (γ t) + B (diskCoord g (γ t)) - F (diskCoord G (H (γ t)))
  have hh : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioi 0 ∧ γ t ∈ ball x r \ {x} := by
    filter_upwards [self_mem_nhdsWithin,ht.eventually (ball_mem_nhds x hr)] with t hp hh
    exact ⟨hp,hh,fun he => outside_iff.mp (ho hp) ((show γ t = x from he).symm ▸ hx)⟩
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hn' := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hs : Tendsto (Complex.exp ∘ L) (𝓝[>] 0) (𝓝 (u/v)) := by
    apply (hu'.div hv' hn').congr'
    filter_upwards [hh] with t hp
    have hy : γ t ≠ x := hp.2.2
    have hy' := sub_ne_zero.mpr (H.injective.ne hy)
    have hy'' := sub_ne_zero.mpr hy
    simp only [comp_apply,L,Complex.exp_sub,Complex.exp_add,hl.2 _ hp.2,e₁ t hp.1,
      show Complex.exp (F (diskCoord G (H (γ t)))) = _ from e₂ t hp.1,Pi.div_apply]
    rw [div_mul_eq_mul_div,← mul_assoc, mul_right_comm, mul_div_cancel_right₀ _ hy'',
      mul_div_mul_left _ _ hy']
  have hs' : ∀ᶠ t in 𝓝[>] 0, ContinuousAt L t := by
    filter_upwards [hh] with t hp
    have ho₀ := isOpen_Ioi.mem_nhds hp.1
    exact (((hl.1.continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hp.2)).comp
      (hc.continuousAt ho₀)).add (h₁.continuousAt ho₀)).sub (h₂.continuousAt ho₀)
  obtain ⟨a,ha⟩ := log_limit_right hs hs' (div_ne_zero hn hn')
  refine ⟨‖a‖+1,?_⟩
  filter_upwards [ha.norm.eventually_lt_const (by linarith : ‖a‖ < ‖a‖+1)] with t htl
  have he : l (γ t) = L t - B (diskCoord g (γ t)) + F (diskCoord G (H (γ t))) := by
    unfold L; ring
  exact he ▸ (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add htl.le le_rfl)) le_rfl)

end LeanLibrary.Tuning
