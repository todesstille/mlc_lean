module

public import LeanLibrary.ComplexDynamics.WindowStability.Result

/-! Repelling half-planes for the parabolic horn and backward approach. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingAccess

open Complex Function Set Filter Metric Topology

variable {F : ℂ → ℂ} {U V D : Set ℂ} {x y t z : ℂ} {r : ℝ}

open LeanLibrary.ProperInverseDisk

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.LogarithmicRotation LeanLibrary.HornNormalization
open LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

variable {f g h : ℂ → ℂ}

open LeanLibrary.HornCovering

open LeanLibrary.AbelSeam
variable {n k : ℕ} {a b w : ℂ} {S : Set ℂ}

open LeanLibrary.HornAttraction

/-- The change of reciprocal coordinate extends across the parabolic puncture. -/
theorem reciprocal_step :
    ∃ a : ℂ, a ≠ 0 ∧ Tendsto (fun z => a / z - a / full z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  obtain ⟨_,g,hg,h0,h⟩ :=
    Dynamics.hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp one_petal
  let a := (g 0)⁻¹
  refine ⟨a, inv_ne_zero h0, ?_⟩
  have hc : ContinuousAt (fun z => a * g z / (1 + z*g z)) 0 :=
    (continuousAt_const.mul hg.continuousAt).div
      (continuousAt_const.add (continuousAt_id.mul hg.continuousAt)) (by simp)
  have ht : Tendsto (fun z => a * g z / (1 + z*g z)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [a,h0] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + z*g z ≠ 0 :=
    (continuousAt_const.add (continuousAt_id.mul hg.continuousAt)).eventually_ne (by simp)
  apply ht.congr'
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,hn.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hd hz0
  have hz' : z ≠ 0 := hz0
  have he : full z = z * (1 + z*g z) := by
    simp only [sub_zero, Nat.reduceAdd] at hz
    linear_combination hz
  rw [he]
  rw [div_eq_iff hd,sub_mul, ← div_div, div_mul_cancel₀ _ hd]
  field_simp [hd]
  ring

theorem inverse_germ : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧
    (∀ᶠ z in 𝓝 0, full (f z) = z) ∧ (∀ᶠ z in 𝓝 0, f (full z) = z) := by
  have ha := full_analytic _ (mem_ball_self one_pos)
  have hn : deriv full 0 ≠ 0 := by
    rw [(agrees (z := 0) (Or.inl rfl)).deriv_eq,multiplier.deriv]
    exact one_ne_zero
  let f := ha.hasStrictDerivAt.localInverse _ _ _ hn
  have hl : ∀ᶠ z in 𝓝 0, f (full z) = z := ha.hasStrictDerivAt.eventually_left_inverse hn
  have hr : ∀ᶠ z in 𝓝 (full 0), full (f z) = z := ha.hasStrictDerivAt.eventually_right_inverse hn
  have hf : AnalyticAt ℂ f (full 0) := ha.analyticAt_localInverse hn
  rw [full_zero] at hr hf
  exact ⟨f,hf,by simpa only [full_zero] using hl.self_of_nhds,hr,hl⟩

end LeanLibrary.RepellingAccess
