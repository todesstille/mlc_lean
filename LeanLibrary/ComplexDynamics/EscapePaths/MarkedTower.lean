module

public import LeanLibrary.ComplexDynamics.EscapePaths.PortPower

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


/-- The infinite backward history determined by one marked passage.
The time at the anchor is kept exactly, including its integer lift. -/
structure MarkedTower (F : ℂ → ℂ) (D : Set ℂ) (Y U : ℂ → ℂ) (L : ℝ)
    (Ω : Set ℂ) (gₙ : ℕ → ℂ → ℂ) (u w : ℂ) (k : ℕ) : Prop
    extends Branches F D (post F)ᶜ Ω U gₙ where
  op : IsOpen Ω
  connected : IsPreconnected Ω
  incoming : Ω ⊆ inlet
  anchor : u ∈ Ω
  origin : w ∈ outlet L
  init : ∀ i : ℕ, gₙ (k+i) u = Y (w-i)

theorem PassageCharts.tower (h : PassageCharts F D Y U L A₀) (ho : IsOpen Ω)
    (hc : Convex ℝ Ω) (hi : Ω ⊆ inlet) (hn : ∀ z ∈ Ω, ∀ n : ℕ, z ≠ n)
    (hu : u ∈ Ω) (hw : w ∈ outlet L) (hh : History F D (Y w) (U u) k) :
    ∃ T, MarkedTower F D Y U L Ω T u w k := by
  obtain ⟨η,hη,hη₀,hη'⟩ := (h.backward hw).with_history (by simp) hh
  have hs : IsSimplyConnected Ω := by
    let _ := hc.contractibleSpace ⟨_,hu⟩
    exact inferInstanceAs (SimplyConnectedSpace Ω)
  obtain ⟨T,ht,hT⟩ := hη.branches h.cover ho hs hu off_post
    (fun _ _ hp ha => hp (post_forward h.fixed ha)) (h.incoming.mono hi)
    (fun _ hz => h.forbidden (hi hz) (hn _ hz)) hη₀.symm
  exact ⟨T,ht,ho,hc.isPreconnected,hi,hu,hw,fun i => (hT _).trans (hη' i)⟩

theorem MarkedTower.coordinate (h : MarkedTower F D Y U L Ω gₙ u w k)
    (d : PassageCharts F D Y U L A₀) (hK : IsCompact K) (hk : K ⊆ Ω) :
    ∀ᶠ n : ℕ in atTop, ∃ B, AnalyticOnNhd ℂ B K ∧ MapsTo B K (outlet L) ∧
      ∀ x ∈ K, Y (B x) = gₙ n x ∧ B x + 1 ∈ outlet L ∧ Y (B x + 1) = F (gₙ n x) := by
  obtain ⟨ε,hε,hε'⟩ := d.sector
  have hr (z) (hz : z ∈ Ω) : deriv U z ≠ 0 :=
    (exists_injOn_nhds_iff_deriv_ne_zero (d.incoming _ (h.incoming hz))).mp
      ⟨inlet,inlet_open.mem_nhds (h.incoming hz),d.inj⟩
  have hl : Tendsto (fun n => gₙ n u) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat k]
    simp only [add_comm _ k,h.init]
    exact d.back w
  have hp := h.toBranches.free_sector (fun he => he (Or.inl rfl)) d.drift h.op h.connected
    hr h.anchor hl hk hK hε
  filter_upwards [hp,hε'] with n he hb
  let B := invFunOn Y (outlet L) ∘ gₙ n
  have hv : IsOpen (outlet L) := isOpen_lt continuous_re continuous_const
  have hy (x) (hx : x ∈ K) := hb _ (off_post (h.avoids n (hk hx))).1 (he x hx)
  have hm (x) (hx : x ∈ K) : gₙ n x ∈ Y '' outlet L := by
    obtain ⟨z,hz,hz',_⟩ := hy x hx
    exact ⟨z,hz,hz'⟩
  refine ⟨B,fun x hx =>
    (inverse_germ hv d.outgoing d.univalent (hm x hx)).comp (h.analytic n x (hk hx)),
    fun x hx => invFunOn_mem (hm x hx),?_⟩
  intro x hx
  obtain ⟨z,hz,hz',hz''⟩ := hy x hx
  have hB : B x = z := by unfold B; rw [comp_apply,← hz',d.univalent.leftInvOn_invFunOn hz]
  rw [hB]
  exact ⟨hz',hz''⟩

end LeanLibrary.EscapePaths
