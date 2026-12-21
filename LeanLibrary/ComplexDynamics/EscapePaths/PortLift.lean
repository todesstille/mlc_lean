module

public import LeanLibrary.ComplexDynamics.EscapePaths.MarkedBackward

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


open LeanLibrary.OutgoingRigidity
variable {s z A₀ : ℂ} {L : ℝ}


theorem inverse_germ (ho : IsOpen V) (ha : AnalyticOnNhd ℂ Y V) (hi : InjOn Y V)
    (hy : v ∈ Y '' V) : AnalyticAt ℂ (invFunOn Y V) v := by
  obtain ⟨z,hz,rfl⟩ := hy
  have hh := ha _ hz
  have hn := (exists_injOn_nhds_iff_deriv_ne_zero hh).mp ⟨V,ho.mem_nhds hz,hi⟩
  let L := hh.hasStrictDerivAt.localInverse _ _ _ hn
  have hL : AnalyticAt ℂ L (Y z) := hh.analyticAt_localInverse hn
  have he : L (Y z) = z := (hh.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  apply hL.congr
  filter_upwards [hh.hasStrictDerivAt.eventually_right_inverse hn,
    hL.continuousAt.eventually (ho.eventually_mem (he.symm ▸ hz))] with x hx hv
  exact ((congrArg (invFunOn Y V) hx).symm.trans (hi.leftInvOn_invFunOn hv)).symm

theorem PassageCharts.develop (h : PassageCharts F D Y U L A₀)
    (ho : IsOpen Ω) (hs : IsSimplyConnected Ω) (hu : u ∈ Ω)
    (hg : AnalyticOnNhd ℂ g Ω) (hm : MapsTo g Ω (post F)ᶜ)
    (hr : ∀ z ∈ Ω, deriv g z ≠ 0)
    (hw : w ∈ outlet L) (hh : History F D (Y w) (g u) k)
    (hK : IsCompact K) (hk : K ⊆ Ω) :
    ∃ B, AnalyticOnNhd ℂ B K ∧ MapsTo B K (outlet L) ∧
      ∃ i : ℕ, B u = w-i ∧ ∀ x ∈ K, History F D (Y (B x)) (g x) (k+i) := by
  obtain ⟨η,hη,hη₀,hη'⟩ := (h.backward hw).with_history (by simp) hh
  obtain ⟨T,ht,hT⟩ := hη.branches h.cover ho hs hu off_post
    (fun _ _ hz ha => hz (post_forward h.fixed ha)) hg hm hη₀.symm
  have hl : Tendsto (fun n => T n u) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat k]
    simp only [hT,add_comm _ k,hη']
    exact h.back w
  obtain ⟨ε,hε,hε'⟩ := h.sector
  let _ := hs.simplyConnectedSpace
  have hc : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hp := ht.free_sector (fun he => he (Or.inl rfl)) h.drift ho hc
    hr hu hl hk hK hε
  obtain ⟨n,⟨he,hb⟩,hn⟩ := ((hp.and hε').and (eventually_ge_atTop k)).exists
  have hy (x) (hx : x ∈ K) : T n x ∈ Y '' outlet L := by
    obtain ⟨z,hz,hz',_⟩ := hb _ (off_post (ht.avoids _ (hk hx))).1 (he x hx)
    exact ⟨z,hz,hz'⟩
  have hv : IsOpen (outlet L) := isOpen_lt continuous_re continuous_const
  refine ⟨invFunOn Y (outlet L) ∘ T n,fun x hx =>
    (inverse_germ hv h.outgoing h.univalent (hy x hx)).comp (ht.analytic n x (hk hx)),
    fun x hx => invFunOn_mem (hy x hx),n-k,?_,?_⟩
  · have hh' : T n u = Y (w-↑(n-k)) := by
      rw [hT,← hη',Nat.add_sub_of_le hn]
    rw [comp_apply,hh']
    exact h.univalent.leftInvOn_invFunOn (outlet_sub hw _)
  intro x hx
  rw [Nat.add_sub_of_le hn,comp_apply,invFunOn_eq (hy x hx)]
  exact ht.history (hk hx) n

end LeanLibrary.EscapePaths
