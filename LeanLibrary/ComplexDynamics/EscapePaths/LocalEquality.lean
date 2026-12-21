module

public import LeanLibrary.ComplexDynamics.EscapePaths.PhaseReturn

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {α β γ : ℕ → ℂ}

theorem Family.sections (h : Family F D G) (s : Sheet F D) (hc : IsCompact K) (hk : K ⊆ D)
    (ht : Tendsto α atTop (𝓝 a)) (he : 0 < ε) :
    ∀ᶠ n in atTop, AnalyticOnNhd ℂ (fun z => G n (α n,z)) K ∧
      ∀ z ∈ K, ‖G n (α n,z) - turn a * F z‖ ≤ ε := by
  have hp (z : ℂ) (hz : z ∈ K) :
      ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 z, AnalyticAt ℂ (fun w => G p.1 (α p.1,w)) p.2 ∧
        ‖G p.1 (α p.1,p.2) - turn a * F p.2‖ ≤ ε := by
    have hu := tendsto_fst.prodMk ((ht.comp tendsto_fst).prodMk_nhds
      (show Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 z) (𝓝 z) from tendsto_snd))
    have hh := (h.limit a _ (hk hz)).comp hu
    have hd := (hh.sub (((s.hol _ (hk hz)).continuousAt.tendsto.comp tendsto_snd).const_mul
      (turn a))).norm
    rw [sub_self,norm_zero] at hd
    filter_upwards [hu.eventually (h.analytic a _ (hk hz)),hd.eventually (ge_mem_nhds he)]
      with p ha hm
    exact ⟨ha.comp (f := fun w => (α p.1,w)) (analyticAt_const.prod analyticAt_id),hm⟩
  filter_upwards [on_compact hc hp] with n hn using
    ⟨fun z hz => (hn z hz).1,fun z hz => (hn z hz).2⟩

/-- Two preimages of the same perturbed target converging to the same
regular preimage eventually coincide, even as the phase varies. -/
theorem Family.equal (h : Family F D G) (s : Sheet F D) (hz : w ∈ D)
    (hd : deriv F w ≠ 0) (ht : Tendsto α atTop (𝓝 a))
    (hβ : Tendsto β atTop (𝓝 w)) (hγ : Tendsto γ atTop (𝓝 w)) :
    ∀ᶠ n in atTop, G n (α n,β n) = G n (α n,γ n) → β n = γ n := by
  let f (z : ℂ) := turn a * F z
  have hf : AnalyticOnNhd ℂ f D := analyticOnNhd_const.mul s.hol
  have hn : deriv f w ≠ 0 := by
    rw [show deriv f w = turn a * deriv F w from
      ((s.hol w hz).differentiableAt.hasDerivAt.const_mul (turn a)).deriv]
    exact mul_ne_zero (show turn a ≠ 0 from Complex.exp_ne_zero _) hd
  obtain ⟨r,δ,_,hw⟩ := windows s.op hf isCompact_singleton
    (singleton_subset_iff.mpr hz) (by rintro _ rfl; exact hn) zero_lt_one
  have hr := hw.pos
  have hδ := hw.lower
  have he : 0 < δ*r/8 := by positivity
  have hc := h.sections s (isCompact_closedBall _ _) (hw.fits _ (mem_singleton w)) ht he
  have hl := (h.limit a w hz).comp (tendsto_id.prodMk (ht.prodMk_nhds hβ))
  have hm := Metric.tendsto_nhds.mp hl _ he
  have hb := closedBall_mem_nhds w (show 0 < 2*r by positivity)
  filter_upwards [hc,hm,hβ.eventually hb,hγ.eventually hb] with n hh hp hx hy
  intro heq
  let P (_ z : ℂ) := G n (α n,z) - G n (α n,β n)
  have ha : MapsTo (fun _ : ℂ => w) univ {w} := fun _ _ => mem_singleton _
  obtain ⟨g,hg,_⟩ := hw.solve (F := P) ha (fun _ _ z hz' => (hh.1 z hz').fun_sub analyticAt_const)
    (by
      intro _ _ z hz'
      have h₁ : ‖G n (α n,z) - f z‖ ≤ δ*r/8 := hh.2 _ hz'
      have h₂ : ‖G n (α n,β n) - f w‖ < δ*r/8 := by rw [← dist_eq_norm]; exact hp
      change ‖G n (α n,z) - G n (α n,β n) - (f z - f w)‖ ≤ _
      rw [show G n (α n,z) - G n (α n,β n) - (f z - f w) =
        (G n (α n,z) - f z) - (G n (α n,β n) - f w) by abel]
      exact (norm_sub_le _ _).trans (by linarith))
  exact (hg.unique _ (mem_univ 0) _ hx (sub_self _)).trans
    (hg.unique _ (mem_univ 0) _ hy (sub_eq_zero.mpr heq.symm)).symm

end LeanLibrary.EscapePaths
