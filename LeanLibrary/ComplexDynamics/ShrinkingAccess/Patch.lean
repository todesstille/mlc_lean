module

public import LeanLibrary.ComplexDynamics.ShrinkingAccess.Shrink

/-! ShrinkingAccess — Patch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ShrinkingAccess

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
variable {G : ℕ → ℂ → ℂ} {c : ℂ}

variable {X : Type*} [TopologicalSpace X] {A : Set X} {p : X → ℂ}
  {W : ℕ → X → ℂ} {i j : X} {d : ℕ → ℕ}

theorem shrinking_patch (hc : IsPreconnected A) (hp : ContinuousOn p A)
    (hr : 0 < r) (hs : ball x r ⊆ postᶜ) (hm : MapsTo p A (closedBall x (r/2)))
    (hw : ∀ n, ContinuousOn (W n) A) (he : ∀ n, ∀ b ∈ A, full^[d n] (W n b) = p b)
    (hd : ∀ n, 0 < d n) (hd' : Tendsto d atTop atTop)
    (hb' : ∀ n b, b ∈ A → ‖W n b‖ < wall)
    (hf : ∀ b ∈ A, terminates (p b)) (hi : i ∈ A)
    (ht : Tendsto (fun n => W n i) atTop (𝓝 c)) :
    TendstoUniformlyOn W (fun _ => c) atTop A := by
  have ha : closedBall x (r/2) ⊆ ball x r := closedBall_subset_ball (by linarith)
  have hb (n : ℕ) := pullback post_free isOpen_ball (convex_ball x r)
    analyticOnNhd_id (show MapsTo id (ball x r) postᶜ from hs) (ha (hm hi)) (he n i hi)
  choose G hG hGi hG' using hb
  have hu : ∀ n, MapsTo (G n) (ball x r) (turn '' region) := by
    intro n z hz
    apply valid_lift (hd n)
    rw [hG' n z hz]
    exact hs hz
  have ht' : Tendsto (fun n => G n (p i)) atTop (𝓝 c) := by simpa only [hGi] using ht
  have hl := shrinking isOpen_ball isPreconnected_ball (fun n => (hG n).differentiableOn)
    (fun n _ h => Or.inr (hu n h)) (ha (hm hi))
    (fun n => by rw [hGi]; exact hb' n _ hi) ht' hd' (by
      intro n z hz
      rw [hG' n z hz]
      exact fun he => hs hz (Or.inl he)) (fun n => terminates_back (n := d n)
        (by rw [hG' n _ (ha (hm hi))];exact hf _ hi))
  have hu' := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hl
    _ ha (isCompact_closedBall _ _)
  have heq (n : ℕ) : EqOn (W n) (G n ∘ p) A := by
    refine unique (n := d n) hc (hw n) ((hG n).continuousOn.comp hp (hm.mono_right ha))
      ?_ ?_ hi (hGi n).symm
    · intro b h
      rw [he n b h]
      exact hs (ha (hm h))
    · intro b h
      rw [he n b h,comp_apply,hG' n _ (ha (hm h))]
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu' ε hε] with n hn b hb'
  rw [heq n hb']
  exact hn _ (hm hb')

end LeanLibrary.ShrinkingAccess
