module

public import LeanLibrary.ComplexDynamics.EscapePaths.Relative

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

/-- A quantitative replacement for the normal-family step of §3.1.
Uniform in the depth of the marked inverse history. -/
theorem CommonDisks.compact (h : CommonDisks gₙ Ω c) (hc : IsPreconnected Ω)
    (hu : u ∈ Ω) (hk : K ⊆ Ω) (hK : IsCompact K) :
    ∃ B > (0:ℝ), ∀ z ∈ K, ∀ n, dist (gₙ n z) c ≤ B * dist (gₙ n u) c := by
  let P (p : ℝ × ℂ) := ∀ n, dist (gₙ n p.2) c ≤ p.1 * dist (gₙ n u) c
  have hh (z) (hz : z ∈ K) : ∀ᶠ p in atTop ×ˢ 𝓝 z, P p := by
    obtain ⟨A,_,ha⟩ := h.compare hc hu (hk hz)
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (2*A)),
      tendsto_snd.eventually (h.near (hk hz))] with p hp hv n
    refine (hv n).1.trans ((mul_le_mul_of_nonneg_left (ha n) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp dist_nonneg
  have he : ∀ᶠ p in atTop ×ˢ 𝓝ˢ K, P p := hK.mem_prod_nhdsSet_of_forall hh
  obtain ⟨_,ha,_,hb,ht⟩ := eventually_prod_iff.mp he
  obtain ⟨B,hB,hp⟩ := (ha.and (eventually_gt_atTop 0)).exists
  exact ⟨B,hp,fun z hz => ht hB (subset_of_mem_nhdsSet hb hz)⟩

theorem CommonDisks.shrink (h : CommonDisks gₙ Ω c) (hc : IsPreconnected Ω)
    (hu : u ∈ Ω) (hk : K ⊆ Ω) (hK : IsCompact K)
    (hl : Tendsto (fun n => gₙ n u) atTop (𝓝 c)) :
    TendstoUniformlyOn gₙ (fun _ => c) atTop K := by
  obtain ⟨B,hB,he⟩ := h.compact hc hu hk hK
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hl _ (div_pos hε hB)] with n hn z hz
  rw [dist_comm]
  exact (he _ hz n).trans_lt ((lt_div_iff₀' hB).mp hn)

end LeanLibrary.EscapePaths
