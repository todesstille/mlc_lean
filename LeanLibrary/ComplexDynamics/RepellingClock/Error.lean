module

public import LeanLibrary.ComplexDynamics.FirstAccess.Result

/-! Repelling Fatou coordinates on the horn inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RepellingClock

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

open LeanLibrary.RepellingAccess

/-- Retain the complex step normalization at the same time as the inverse disk. -/
theorem normalized :
    ∃ P : Access, Tendsto (fun z => P.a / z - P.a / full z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  obtain ⟨a,ha,ht⟩ := reciprocal_step
  obtain ⟨f,hf,h0,hr,hl⟩ := inverse_germ
  have he : ∀ᶠ z in 𝓝 0, z ≠ 0 → (a / full z).re + 1/2 < (a / z).re := by
    have H := (continuous_re.continuousAt.tendsto.comp ht).eventually
      (lt_mem_nhds (show (1:ℝ)/2 < (1:ℂ).re by simp; norm_num))
    filter_upwards [eventually_nhdsWithin_iff.mp H] with z hz hn
    have hw : (1:ℝ)/2 < (a/z - a/full z).re := hz hn
    rw [sub_re] at hw
    linarith
  have hh : ∀ᶠ z in 𝓝 0, z ≠ 0 → (a / z).re + 1/2 < (a / f z).re := by
    have hp : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [h0] using hf.continuousAt.tendsto
    filter_upwards [hr,hp.eventually he] with z hq hz hn
    have hc : f z ≠ 0 := fun h => hn (by rw [← hq,h,full_zero])
    simpa only [hq] using hz hc
  obtain ⟨s,hs,h⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and (hl.and (hr.and (he.and hh))))
  have hb : ∀ z ∈ ball (0:ℂ) (min s (1/2)), dist z 0 < s :=
    fun z hz => lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _)
  exact ⟨⟨a,ha,f,_,lt_min hs (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    h0,fun z hz => (h (hb z hz)).1,fun z hz => (h (hb z hz)).2.1,
    fun z hz => (h (hb z hz)).2.2.1,fun z hz => (h (hb z hz)).2.2.2.1,
    fun z hz => (h (hb z hz)).2.2.2.2⟩,ht⟩

variable (P : Access)

theorem inverse_error (ht : Tendsto (fun z => P.a / z - P.a / full z) (𝓝[≠] (0 : ℂ)) (𝓝 1)) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 1 ∧
      ∀ᶠ z in 𝓝[≠] 0, P.a / P.f z - P.a / z = h z := by
  obtain ⟨_,g,hg,h0,h⟩ :=
    Dynamics.hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp one_petal
  let H (z : ℂ) := P.a * g z / (1 + z * g z)
  have hc : AnalyticAt ℂ H 0 :=
    (analyticAt_const.fun_mul hg).fun_div
      (analyticAt_const.fun_add (analyticAt_id.fun_mul hg)) (by simp)
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + z*g z ≠ 0 :=
    (continuousAt_const.add (continuousAt_id.mul hg.continuousAt)).eventually_ne (by simp)
  have he : ∀ᶠ z in 𝓝[≠] 0, P.a / z - P.a / full z = H z := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,hn.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hd hz0
    have hz' : z ≠ 0 := hz0
    have hh : full z = z * (1 + z*g z) := by
      simp only [sub_zero, Nat.reduceAdd] at hz
      linear_combination hz
    symm
    unfold H
    rw [hh,div_eq_iff hd,sub_mul,← div_div,div_mul_cancel₀ _ hd]
    field_simp [hd]
    ring
  have hh : H 0 = 1 := tendsto_nhds_unique
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (ht.congr' he)
  have hf := P.hol _ (mem_ball_self P.pos)
  have hp : Tendsto P.f (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [P.zero] using (hf.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds _ P.pos)] with z hz hb
    exact fun hn => hz (by rw [← P.right _ hb,show P.f z = 0 from hn,full_zero];rfl)
  have hH : AnalyticAt ℂ H (P.f 0) := by rwa [P.zero]
  refine ⟨H ∘ P.f,hH.comp hf,by rw [comp_apply,P.zero,hh],?_⟩
  filter_upwards [hp.eventually he,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:ℂ) P.pos)] with z hz hb
  rwa [P.right z hb] at hz

end LeanLibrary.RepellingClock
