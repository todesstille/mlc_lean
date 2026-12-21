module

public import LeanLibrary.ComplexDynamics.KoenigsGerms.Result

/-! Part I §6. Degree-one logarithms of the two linearized changes of coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrientedGerms

open Complex Function Set Filter Metric Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.StraightenedOrbits
variable {f g h u v : ℂ → ℂ} {x y z a b : ℂ} {r t R : ℝ} {n : ℕ}

open LeanLibrary.KoenigsGerms

open LeanLibrary.Surgery LeanLibrary.Tuning
variable {U V H J l : ℂ → ℂ} {Φ : ℂ ≃ₜ ℂ}

/-- Orientation at a single point, stated on a punctured germ. -/
structure Direct (H : ℂ → ℂ) (x y : ℂ) : Prop where
  center : H x = y
  cont : ∀ᶠ z in 𝓝 x, ContinuousAt H z
  branch : ∃ l : ℂ → ℂ, ∀ᶠ z in 𝓝[≠] x, ContinuousAt l z ∧
    Complex.exp (l z) * (z-x) = H z-y

theorem Direct.tends (h : Direct H x y) : Tendsto H (𝓝 x) (𝓝 y) := by
  rw [← h.center]
  exact h.cont.self_of_nhds

theorem Direct.punctured (h : Direct H x y) : Tendsto H (𝓝[≠] x) (𝓝[≠] y) := by
  obtain ⟨l,hl⟩ := h.branch
  refine tendsto_nhdsWithin_iff.mpr ⟨h.tends.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [hl,self_mem_nhdsWithin] with z hz hn
  change H z ≠ y
  exact sub_ne_zero.mp (hz.2 ▸ mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr hn))

theorem Direct.comp (g : Direct J y z) (h : Direct H x y) : Direct (J ∘ H) x z := by
  obtain ⟨l,hl⟩ := h.branch
  obtain ⟨k,hk⟩ := g.branch
  refine ⟨by rw [comp_apply,h.center,g.center],?_,fun w => k (H w) + l w,?_⟩
  · filter_upwards [h.cont,h.tends.eventually g.cont] with w hw hw' using hw'.comp hw
  · filter_upwards [hl,h.punctured.eventually hk,h.cont.filter_mono nhdsWithin_le_nhds]
      with w hw hw' hc
    exact ⟨(hw'.1.comp hc).add hw.1,by
      rw [Complex.exp_add,mul_assoc,hw.2,hw'.2,comp_apply]⟩

theorem Direct.tangent (ha : AnalyticAt ℂ f x) (hx : f x = y) (hd : deriv f x = 1) :
    Direct f x y := by
  have hh : AnalyticAt ℂ (fun z => Complex.log (dslope f x z)) x :=
    (ha.dslope x).clog (by rw [dslope_same,hd];exact Complex.one_mem_slitPlane)
  refine ⟨hx,ha.eventually_analyticAt.mono fun z hz => hz.continuousAt,
    fun z => Complex.log (dslope f x z),?_⟩
  have hn := (ha.dslope x).continuousAt.eventually_ne
    (show dslope f x x ≠ 0 by rw [dslope_same,hd];exact one_ne_zero)
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hh.eventually_analyticAt,hn] with z hz hz'
  refine ⟨hz.continuousAt,?_⟩
  rw [Complex.exp_log hz',mul_comm,← smul_eq_mul,sub_smul_dslope,hx]

theorem Direct.plane (hp : PlaneQC Φ) (hx : Φ x = y) : Direct Φ x y := by
  obtain ⟨r,hr,l,hl⟩ := log_disk hp x
  refine ⟨hx,Eventually.of_forall fun _ => Φ.continuous.continuousAt,l,?_⟩
  have hh : ∀ᶠ z in 𝓝[≠] x, z ∈ ball x r \ {x} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  filter_upwards [hh] with z hz
  exact ⟨hl.1.continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz),
    by rw [hl.2 z hz,div_mul_cancel₀ _ (sub_ne_zero.mpr (show z ≠ x from hz.2)),hx]⟩

theorem Direct.reverse (h : Direct H x y) (hg : J y = x)
    (hc : ∀ᶠ z in 𝓝 y, ContinuousAt J z) (hr : ∀ᶠ z in 𝓝 y, H (J z) = z) :
    Direct J y x := by
  obtain ⟨l,hl⟩ := h.branch
  have ht : Tendsto J (𝓝[≠] y) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [← hg]; exact hc.self_of_nhds.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
    intro he
    exact hn (hz.symm.trans ((congrArg H (show J z = x from he)).trans h.center))
  refine ⟨hg,hc,fun z => -l (J z),?_⟩
  filter_upwards [ht.eventually hl,hc.filter_mono nhdsWithin_le_nhds,
    hr.filter_mono nhdsWithin_le_nhds] with z hz hc' hr'
  refine ⟨(hz.1.comp hc').neg,?_⟩
  have he := hz.2
  rw [hr'] at he
  rw [Complex.exp_neg,← he,inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

end LeanLibrary.OrientedGerms
