module

public import LeanLibrary.ComplexDynamics.EscapePaths.Middle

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

variable {H C' : ℕ → J → ℂ → ℂ} {b' q' : J → ℂ} {r' δ' η : ℝ}

def escaping (E : ℕ → ℂ → Set ℂ) (n : ℕ) := {z : ℂ | turn z ∈ E n z}

theorem Route.connection {n : ℕ} (h : Route P b r f)
    (he : ∀ t, turn (f t) ∈ E n (f t)) (hk : disks b r ⊆ K) :
    JoinedIn (K ∩ escaping E n) (f 0) (f 1) := by
  refine ⟨⟨⟨f,h.cont⟩,rfl,rfl⟩,?_⟩
  intro t
  exact ⟨hk (show f t ∈ disks b r from mem_iUnion.mpr
    ⟨t,mem_closedBall.mpr (by linarith [h.near t,h.pos])⟩),he t⟩

/-- Removal of one ordinary step in the perturbed family. Only the
incoming seam uses the actual G at the middle target. The outgoing
seam uses equality of the two targets on an endpoint neighbourhood.
K is fixed before the perturbation index n. -/
theorem remove_step (s : Sheet F D) (hg : Family F D G) (hr : Reads F D G E)
    (hb : MarkedPath F D (k+1) b q) (hd : SafeDisks F D (k+1) b r δ)
    (hc : Outside E b q r C) (ha : Anchor F D k a R η)
    (hm : Middle E a (phaseMark F k a) R η H)
    (hb' : MarkedPath F D k b' q') (hd' : SafeDisks F D k b' r' δ')
    (hc' : Outside E b' q' r' C')
    (hx : dist (b 1) a < R) (hy : dist (b' 0) a < R)
    (hl : Tendsto (uncurry (fun n => H n 0)) (atTop ×ˢ 𝓝 (b 1))
      (𝓝 (phaseMark F k (b 1))))
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (b 1),
      G p.1 (p.2,H p.1 0 p.2) = C p.1 1 p.2)
    (he' : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (b' 0), H p.1 1 p.2 = C' p.1 0 p.2) :
    ∃ K : Set ℂ, IsCompact K ∧ ∃ x y : ℕ → ℂ,
      Tendsto x atTop (𝓝 (b 0)) ∧ Tendsto y atTop (𝓝 (b' 1)) ∧
      ∀ᶠ n in atTop, JoinedIn (K ∩ escaping E n) (x n) (y n) ∧
        moved G (k+1) n (x n) = C n 0 (x n) ∧ moved G k n (y n) = C' n 1 (y n) ∧
        (∀ z ∈ closedBall (b 0) (2*r), moved G (k+1) n z = C n 0 z → z = x n) ∧
        (∀ z ∈ closedBall (b' 1) (2*r'), moved G k n z = C' n 1 z → z = y n) := by
  obtain ⟨f,hf,hF⟩ := hd.select hb s hg hr hc.toDeforms hc.out
  obtain ⟨u,hu⟩ := ha.follow s hg hr hm
  obtain ⟨g,hg',hG⟩ := hd'.select hb' s hg hr hc'.toDeforms hc'.out
  have h₁ := hb.first_seam s hg hf (hF.mono fun _ h => h.1) hl he hx (hu.mono fun _ h => h.1)
  have h₂ := second_seam hg' (hG.mono fun _ h => h.1) hy (hu.mono fun _ h => h.1) he'
  let K := disks b r ∪ disks (fun _ => a) R ∪ disks b' r'
  have hK : IsCompact K := ((disks_compact hb.cont r).union
    (disks_compact continuous_const R)).union (disks_compact hb'.cont r')
  refine ⟨K,hK,fun n => f n 0,fun n => g n 1,hf.tendsto_at 0,hg'.tendsto_at 1,?_⟩
  filter_upwards [h₁,h₂,hF,hG,hu] with n hn hn' h₀ h₃ h₄
  have hj : JoinedIn (K ∩ escaping E n) (f n 0) (f n 1) :=
    h₀.1.connection h₀.2 (fun _ hz => Or.inl (Or.inl hz))
  have hk : JoinedIn (K ∩ escaping E n) (u n 0) (u n 1) :=
    h₄.1.connection h₄.2 (fun _ hz => Or.inl (Or.inr hz))
  have hw : JoinedIn (K ∩ escaping E n) (g n 0) (g n 1) :=
    h₃.1.connection h₃.2 (fun _ hz => Or.inr hz)
  rw [hn] at hj
  rw [hn'] at hw
  exact ⟨(hj.trans hk).trans hw,sub_eq_zero.mp (h₀.1.root 0),sub_eq_zero.mp (h₃.1.root 1),
    fun z hz he => h₀.1.only _ _ hz (sub_eq_zero.mpr he),
    fun z hz he => h₃.1.only _ _ hz (sub_eq_zero.mpr he)⟩

end LeanLibrary.EscapePaths
