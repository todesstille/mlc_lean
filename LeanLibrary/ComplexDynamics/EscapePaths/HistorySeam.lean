module

public import LeanLibrary.ComplexDynamics.EscapePaths.BranchMotion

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

theorem RealHistory.unique (h : RealHistory a G v k x (tipOf W 0))
    (h' : RealHistory a G v k y (tipOf W 0)) (hv : History F D v (q 0) k)
    (s : Sheet F D) (hs : Exterior F D S) (hr : S ⊆ regular_values)
    (hg : RootFamily a F D G) (hp : q 0 ∈ S) (hw : NearPath a q W) :
    ∀ᶠ u in nearby a, x u.1 u.2 = y u.1 u.2 := by
  obtain ⟨_,_,_,hu⟩ := hv.realize s hs hr hg hp hw
  filter_upwards [hu x h,hu y h'] with u hx hy using hx.trans hy.symm

theorem seam_of_histories (s : Sheet F D) (hs : Exterior F D S) (hr : S ⊆ regular_values)
    (hg : RootFamily a F D G) (hp : q 0 ∈ S) (hw : NearPath a q W)
    (hv : History F D v (q 0) (k+1))
    (h₀ : RealHistory a G v (k+1) (tipOf C 0) (tipOf W 0))
    (h₁ : RealHistory a G (F v) k (tipOf C 1) (tipOf W 0))
    (ho : ∀ᶠ p in nearby a, ∀ t, C p.1 t p.2 ≠ 0 ∧ C p.1 t p.2 ∈ E p.1 p.2) :
    ReturnTo a D G E C W k :=
  ⟨h₁.unique (h₀.drop hg hv.start) hv.drop s hs hr hg hp hw,ho,h₁.hit,
    h₁.compact hv.drop s hg⟩

theorem Reference.selected_in (h : Reference F D K Z) (s : Sheet F D) (d : Cut K)
    (hs : Exterior F D S) (hS : S ⊆ Kᶜ) (hg : RootFamily a F D G) (hr : Reads F D G E)
    (p : BoundaryLoop D b) (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1)
    (ha : FirstAttachments F D S G E (target (b 0)) W a)
    (hv : History F D (Z 0 0) (target (b 0)) (l+1))
    (he : target ∘ q = Z 0) :
    ∃ x, RealHistory a G (Z 0 0) (l+1) x (tipOf W 0) ∧
      JoinedLog a E S (q 0) (q 1) x (moveOnce G x) := by
  have hp := hs.beyond (p.outside 0)
  obtain ⟨C,_,hx,_⟩ := hv.realize s hs (hS.trans d.complement) hg hp (hw.near a)
  have he₀ := ha.history s hs (hS.trans d.complement) hg hr hp hw rfl hv hx
  have he₁ := ha.history s hs (hS.trans d.complement) hg hr hp hw rfl hv.drop (hx.drop hg hv.start)
  refine ⟨_,hx,any_class (hS.trans d.complement) (p.winds hs hw hm a) ?_ ?_⟩
  · rw [show target (q 0) = Z 0 0 from congrFun he 0]; exact he₀
  · rw [show target (q 1) = Z 0 1 from congrFun he 1,← h.shift]; exact he₁

theorem Reference.selected (h : Reference F D K Z) (s : Sheet F D) (d : Cut K)
    (hs : Exterior F D Kᶜ) (hg : RootFamily a F D G) (hr : Reads F D G E)
    (p : BoundaryLoop D b) (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1)
    (ha : FirstAttachments F D Kᶜ G E (target (b 0)) W a)
    (hv : History F D (Z 0 0) (target (b 0)) (l+1))
    (he : target ∘ q = Z 0) :
    ∃ x, RealHistory a G (Z 0 0) (l+1) x (tipOf W 0) ∧
      JoinedLog a E Kᶜ (q 0) (q 1) x (moveOnce G x) :=
  h.selected_in s d hs (Subset.refl _) hg hr p hw hm ha hv he

end LeanLibrary.EscapePaths
