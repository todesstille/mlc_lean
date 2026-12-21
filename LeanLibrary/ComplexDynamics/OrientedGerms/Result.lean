module

public import LeanLibrary.ComplexDynamics.OrientedGerms.Coordinates

/-! OrientedGerms — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrientedGerms

open Complex Function Set Filter Metric Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.StraightenedOrbits
variable {f g h u v : ℂ → ℂ} {x y z a b : ℂ} {r t R : ℝ} {n : ℕ}

open LeanLibrary.KoenigsGerms

open LeanLibrary.Surgery LeanLibrary.Tuning
variable {U V H J l : ℂ → ℂ} {Φ : ℂ ≃ₜ ℂ}

theorem stationary (hc : ∀ᶠ z in 𝓝[≠] x, ContinuousAt l z)
    (he : ∀ᶠ z in 𝓝[≠] x, Complex.exp (l z) = a) (hn : a ≠ 0) :
    ∃ d : ℂ, Complex.exp d = a ∧ ∀ᶠ z in 𝓝[≠] x, l z = d := by
  obtain ⟨d,hd,ht⟩ := log_limit_nonzero (tendsto_const_nhds.congr'
    (he.mono fun _ hz => hz.symm)) hc hn
  obtain ⟨_,hg⟩ := coordinate_of_regular (Complex.differentiable_exp.analyticAt d)
    (by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero d)
  obtain ⟨W,hw,hi⟩ := hg.univalent
  refine ⟨d,hd,?_⟩
  filter_upwards [ht.eventually (eventually_mem_set.mpr hw),he] with z hz hz'
  exact hi hz (mem_of_mem_nhds hw) (hz'.trans hd.symm)

theorem Similar.displacement (h : Similar H J b a) :
    ∃ (l : ℂ → ℂ) (d : ℂ), Complex.exp d = a/b ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), ContinuousAt l z ∧ Complex.exp (l z) * z = H z ∧
        l (b*z) = l z + d := by
  obtain ⟨l,hl⟩ := h.oriented.branch
  have ha := norm_pos_iff.mp (zero_lt_one.trans h.target)
  have hb := norm_pos_iff.mp (zero_lt_one.trans h.source)
  have ht : Tendsto (fun z => b*z) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using
        (tendsto_const_nhds (x := b) |>.mul (tendsto_id.mono_left
          (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 (0:ℂ))))
    · exact eventually_mem_nhdsWithin.mono fun _ hz => mul_ne_zero hb hz
  have hw : ∀ᶠ z in 𝓝[≠] (0:ℂ), ContinuousAt (fun z => l (b*z)-l z) z ∧
      Complex.exp (l (b*z)-l z) = a/b := by
    filter_upwards [hl,ht.eventually hl,h.forward.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hz' hf hn
    refine ⟨(hz'.1.comp (continuousAt_const.mul continuousAt_id)).sub hz.1,?_⟩
    have hu := hz.2
    have hv := hz'.2
    rw [sub_zero,sub_zero] at hu
    rw [sub_zero,sub_zero,hf,← hu] at hv
    rw [Complex.exp_sub,div_eq_div_iff (Complex.exp_ne_zero _) hb]
    apply mul_right_cancel₀ (show z ≠ 0 from hn)
    rwa [mul_assoc,mul_assoc]
  obtain ⟨d,hd,he⟩ := stationary (hw.mono fun _ hw => hw.1)
    (hw.mono fun _ hw => hw.2) (div_ne_zero ha hb)
  refine ⟨l,d,hd,?_⟩
  filter_upwards [hl,he] with z hz hz'
  exact ⟨hz.1,by simpa using hz.2,(sub_eq_iff_eq_add'.mp hz')⟩

end LeanLibrary.OrientedGerms
