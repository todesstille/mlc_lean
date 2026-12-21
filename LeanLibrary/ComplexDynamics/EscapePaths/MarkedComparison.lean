module

public import LeanLibrary.ComplexDynamics.EscapePaths.MarkedTower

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


/-- On every compact connected part of the clock domain we can recover
the chosen inverse sheet from all sufficiently deep levels of the tower. -/
theorem MarkedTower.align (h : MarkedTower F D Y U L Ω gₙ u w k)
    (d : Port F D Y U L s c A₀ X) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hc : IsPreconnected K) (hu : u ∈ K) (hg : ContinuousOn g K)
    (hm : MapsTo g K (component (filledDomain F D Y U L s c)))
    (he : ∀ t ∈ K, X (g t) = target (s*t)) (hi : g u = target (s*w+c))
    (hr : ∀ t ∈ K, target (s*t) ∈ regular_values) :
    ∀ᶠ n : ℕ in atTop, ∃ B, AnalyticOnNhd ℂ B K ∧ MapsTo B K (outlet L) ∧
      ∀ t ∈ K, Y (B t) = gₙ n t ∧ B t + 1 ∈ outlet L ∧ Y (B t + 1) = F (gₙ n t) ∧
        g t = target (s * B t + c) := by
  filter_upwards [h.coordinate d.charts hK hk,eventually_ge_atTop k] with n hn hnk
  obtain ⟨B,hB,hY,hH⟩ := hn
  have hb : B u = w-↑(n-k) := d.charts.univalent (hY hu) (outlet_sub h.origin _) (by
    rw [(hH _ hu).1,← h.init,Nat.add_sub_of_le hnk])
  let T (t : ℂ) := target (s * B t + c)
  have ht : ContinuousOn T K :=
    target_cont.comp_continuousOn ((continuousOn_const.mul hB.continuousOn).add continuousOn_const)
  have hh : EqOn T g K := by
    refine d.regular (P := fun t => target (s*t)) hc hu (fun _ hx => hr _ hx)
      hg hm he ht (by dsimp [T]; rw [hb,signed_minus d.sign,hi]) ?_
    intro t ht'
    refine ⟨_,hY ht',_,h.incoming (hk ht'),n,rfl,?_,rfl⟩
    rw [(hH _ ht').1]
    exact h.toBranches.history (hk ht') n
  exact ⟨B,hB,hY,fun t ht => ⟨(hH _ ht).1,(hH _ ht).2.1,(hH _ ht).2.2,(hh ht).symm⟩⟩

theorem equal_lifts (hc : IsPreconnected K) (hu : u ∈ K)
    (hg : ContinuousOn g K) (ha : ContinuousOn A K)
    (he : ∀ t ∈ K, target (g t) = target (A t)) (hi : g u = A u) : EqOn g A K := by
  have hh := Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hc
    ((continuousOn_const (c := kappa)).mul hg.neg)
    ((continuousOn_const (c := kappa)).mul ha.neg)
    (fun z hz => Subtype.ext (he _ hz)) hu (congrArg (fun z => kappa * -z) hi)
  exact fun _ hz => neg_injective (mul_left_cancel₀ kappa_size.2.2 (hh hz))

end LeanLibrary.EscapePaths
