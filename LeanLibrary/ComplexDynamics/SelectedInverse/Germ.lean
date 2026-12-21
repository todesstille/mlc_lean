module

public import LeanLibrary.ComplexDynamics.SelectedInverse.Choice

/-! SelectedInverse — Germ. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SelectedInverse

open LeanLibrary.AnalyticMotion LeanLibrary.BranchTransport LeanLibrary.MovingMark
open LeanLibrary.CriticalTransit
open Complex Function Set Filter Metric Topology

variable {F G X Y : ℕ → ℂ → ℂ} {f g u v : ℂ → ℂ} {x y z c : ℂ}
variable {S K : Set ℂ} {r ε : ℝ} {D : ℕ → ℂ → Prop}

theorem unique_local (ha : AnalyticAt ℂ f (u z)) (hd : deriv f (u z) ≠ 0)
    (hg : AnalyticAt ℂ g z) (hi : InjOn f S) (hm : ∀ᶠ t in 𝓝 z, u t ∈ S)
    (he : ∀ᶠ t in 𝓝 z, f (u t) = g t) (hx : S ∈ 𝓝 (u z)) :
    AnalyticAt ℂ u z := by
  obtain ⟨b,hb,hl,hr,_⟩ := first_near ha hd
  rw [he.self_of_nhds] at hb hr
  have hc := (hb.comp hg).continuousAt
  have hz : (b ∘ g) z = u z := by rw [comp_apply,← he.self_of_nhds,hl.self_of_nhds]
  refine (hb.comp hg).congr ?_
  have hS : S ∈ 𝓝 ((b ∘ g) z) := hz.symm ▸ hx
  filter_upwards [hc.eventually hS,hm,he,hg.continuousAt.eventually hr] with t ht hu h ht'
  exact hi ht hu (ht'.trans h.symm)

theorem tends (hf : Moves F f (u z)) (hd : deriv f (u z) ≠ 0)
    (hu : ContinuousAt u z) (hg : Joint G z (f (u z))) :
    Joint (pick F u G) z (u z) :=
  Metric.tendsto_nhds.mpr fun _ h => (chosen hf hd hu hg h).mono fun _ ht => ht.2

theorem solve (hf : Moves F f (u z)) (hd : deriv f (u z) ≠ 0)
    (hu : ContinuousAt u z) (hg : Moves G g z) (he : ∀ᶠ t in 𝓝 z, f (u t) = g t) :
    Moves (pick F u G) u z ∧ ∀ᶠ p in along z, F p.1 (pick F u G p.1 p.2) = G p.1 p.2 ∧
      deriv (F p.1) (pick F u G p.1 p.2) ≠ 0 := by
  have hv : AnalyticAt ℂ u z := by
    obtain ⟨t,ht,hl,_,_⟩ := first_near hf.analytic hd
    rw [he.self_of_nhds] at ht
    apply (ht.comp hg.analytic).congr
    filter_upwards [hu.eventually hl,he] with y hy hy' using by
      rwa [comp_apply,← hy']
  have ht : Joint G z (f (u z)) := by rw [he.self_of_nhds];exact hg.limit
  have ht' := tends hf hd hu ht
  have hr := ht'.pair.eventually hf.regular
  have hne := (hf.derivative.limit.eval index_limit (show Tendsto
    (fun p : ℕ × ℂ => pick F u G p.1 p.2) (along z) (𝓝 (u z)) from ht')).eventually
    (eventually_ne_nhds hd)
  have heq := (chosen hf hd hu ht (show (0:ℝ) < 1 by norm_num)).mono fun _ h => h.1
  refine ⟨⟨hv,?_,?_⟩,heq.and hne⟩
  · obtain ⟨r,hr',hi⟩ := hf.local_inj hd
    obtain ⟨S,hS,hz,hb⟩ := unpack (P := fun i y =>
      F i (pick F u G i y) = G i y ∧ pick F u G i y ∈ ball (u z) r)
      (heq.and (Tendsto.eventually ht' (ball_mem_nhds _ hr')))
    filter_upwards [hr,hne,hg.regular,index_limit.eventually hi,index_limit.eventually hb,
      point_limit.eventually (hS.eventually_mem hz)] with p ha h' hc hj ht'' hy
    have hh := (hS.eventually_mem hy).mono fun t ht => ht'' t ht
    exact unique_local ha h' hc hj (hh.mono fun _ h => h.2) (hh.mono fun _ h => h.1)
      (isOpen_ball.mem_nhds (ht'' _ hy).2)
  · filter_upwards [hv.continuousAt.eventually hf.eventually,
      hv.continuousAt.eventually (hf.analytic.deriv.continuousAt.eventually (eventually_ne_nhds hd)),
      hv.eventually_analyticAt,hg.limits,he] with y h h' ha ht hy
    exact tends h h' ha.continuousAt (by rw [hy];exact ht)

end LeanLibrary.SelectedInverse
