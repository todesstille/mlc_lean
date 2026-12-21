module

public import LeanLibrary.ComplexDynamics.EscapePaths.HistorySeam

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

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open TauCeti

variable {Ω : Set ℂ} {gₙ : ℕ → ℂ → ℂ} {ξ : ℕ → ℂ}


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {x y : ℕ → ℂ → ℂ} {Z : ℕ → J → ℂ} {A₀ : ℂ}

/-- §6.1. Pull the whole path into an arbitrarily narrow repelling
sector. The number of preparatory steps n is chosen before the
perturbation tends to the root. Both endpoint equations are exact. -/
theorem Reference.deep_in (h : Reference F D K Z) (s : Sheet F D) (d : Cut K)
    (hs : Exterior F D Kᶜ) (hs₀ : Exterior F D S) (hS : S ⊆ Kᶜ) (hg : RootFamily a F D G) (hr : Reads F D G E)
    (p : BoundaryLoop D b) (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1)
    (ha : FirstAttachments F D S G E (target (b 0)) W a)
    (hv : History F D (Z 0 0) (target (b 0)) (l+1)) (hd : Drift F A₀) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ f H, NearPath a f H ∧ ReturnTo a D G E H W (l+n) ∧
      f 0 = Z n 0 ∧ f 1 = Z n 1 ∧ ∀ t, f t ∈ S ∧ ‖reverseTime A₀ (f t) - n‖ ≤ ε*n := by
  obtain ⟨q,hq,hq'⟩ := h.log d
  obtain ⟨gₙ,hgₙ,he⟩ := h.tower s d hs hq hq'
  obtain ⟨x,hx,L,C,hL,hC,hcut,h0,h1,ho⟩ := h.selected_in s d hs₀ hS hg hr p hw hm ha hv hq'
  have hu := d.log_path hL h0 (fun t => hS (hcut t))
  have hstart : q 0 ∈ outer K (q 0) := by simpa only [h0] using hu 0
  have hl : Tendsto (fun n => gₙ n (q 0)) atTop (𝓝 0) :=
    h.limit.congr' (Eventually.of_forall fun n => (congrFun (he n) 0).symm)
  have hc := hgₙ.sector d hd hstart hl (range_subset_iff.mpr hu) (isCompact_range hL) hε
  have hback (n : ℕ) (t : J) : gₙ n (L t) ∈ S := by
    induction n with
    | zero => rw [hgₙ.start]; exact hcut t
    | succ n ih =>
      apply hs₀.back _ (hgₙ.inside _ (hu t))
      rwa [hgₙ.step _ _ (hu t)]
  have hp := hs.beyond (p.outside 0)
  filter_upwards [hc] with n hn
  obtain ⟨H,hH,hh⟩ := hgₙ.motion s d hg hr hL hu hC (ho.mono fun _ hh => hh.2.2) n
  let f := gₙ n ∘ L
  have hf₀ : f 0 = Z n 0 := by rw [show f 0 = gₙ n (L 0) from rfl,h0]; exact congrFun (he n) 0
  have hf₁ : f 1 = Z n 1 := by rw [show f 1 = gₙ n (L 1) from rfl,h1]; exact congrFun (he n) 1
  refine ⟨f,H,hH,?_,hf₀,hf₁,fun t => ⟨hback n t,hn _ (mem_range_self t)⟩⟩
  have hv' : History F D (target (q 0)) (target (b 0)) (l+1) := by
    rw [show target (q 0) = Z 0 0 from congrFun hq' 0]; exact hv
  have hdeep := hgₙ.more hstart hv' n
  rw [show gₙ n (q 0) = Z n 0 from congrFun (he n) 0,Nat.add_right_comm l 1 n] at hdeep
  apply seam_of_histories s hs d.complement hg hp (hw.near a) hdeep
  · rw [← Nat.add_right_comm l 1 n]
    apply hx.more
    · rw [← hf₀]; exact hH.point 0
    filter_upwards [hh,ho] with u hu hv using (hu 0).2.2.trans hv.1
  · apply (hx.drop hg hv.start).more
    · rw [h.shift,← hf₁]; exact hH.point 1
    filter_upwards [hh,ho] with u hu hv using (hu 1).2.2.trans hv.2.1
  exact hh.mono fun _ hv t => ⟨(hv t).1,(hv t).2.1⟩

theorem Reference.deep (h : Reference F D K Z) (s : Sheet F D) (d : Cut K)
    (hs : Exterior F D Kᶜ) (hg : RootFamily a F D G) (hr : Reads F D G E)
    (p : BoundaryLoop D b) (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1)
    (ha : FirstAttachments F D Kᶜ G E (target (b 0)) W a)
    (hv : History F D (Z 0 0) (target (b 0)) (l+1)) (hd : Drift F A₀) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ f H, NearPath a f H ∧ ReturnTo a D G E H W (l+n) ∧
      f 0 = Z n 0 ∧ f 1 = Z n 1 ∧ ∀ t, f t ∉ K ∧ ‖reverseTime A₀ (f t) - n‖ ≤ ε*n :=
  h.deep_in s d hs hs (Subset.refl _) hg hr p hw hm ha hv hd hε

end LeanLibrary.EscapePaths
