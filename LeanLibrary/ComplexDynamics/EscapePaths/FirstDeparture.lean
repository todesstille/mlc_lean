module

public import LeanLibrary.ComplexDynamics.EscapePaths.MarkedBreak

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


/-- Index the first change of inverse branch in the analytic tower,
rather than choosing a time depending on the point of the path. -/
theorem MarkedTower.departure_planar (h : MarkedTower F D Y U L Ω gₙ u w k)
    (d : PassageCharts F D Y U L A₀) (hs : Planar F D) (hc : Convex ℝ Ω)
    (ha : ∀ t ∈ Ω, t + 1 ∈ Ω) (hb : ∃ n : ℕ, gₙ (n+1) (u+1) ≠ gₙ n u) :
    ∃ j : ℕ, ∀ t ∈ Ω, F (gₙ (j+1) (t+(j+1:ℕ))) = U (t+1) ∧
      gₙ (j+1) (t+(j+1:ℕ)) ≠ U t := by
  classical
  have hadd (i : ℕ) (t : ℂ) (ht : t ∈ Ω) : t+i ∈ Ω := by
    induction i with
    | zero => simpa
    | succ i ih => simpa only [Nat.cast_succ,← add_assoc] using ha _ ih
  let P (n : ℕ) := ∃ x ∈ Ω, gₙ (n+1) (x+1) ≠ gₙ n x
  have hex : ∃ n, P n := by obtain ⟨n,hn⟩ := hb; exact ⟨n,u,h.anchor,hn⟩
  let j := Nat.find hex
  have hh (i : ℕ) (hi : i ≤ j) (t : ℂ) (ht : t ∈ Ω) : gₙ i (t+i) = U t := by
    induction i with
    | zero => simp [h.start]
    | succ i ih =>
      rw [Nat.cast_succ,← add_assoc,← ih (by omega)]
      by_contra hn
      exact Nat.find_min hex (show i < j from hi) ⟨_,hadd _ _ ht,hn⟩
  have h₁ (t : ℂ) (ht : t ∈ Ω) :
      F (gₙ (j+1) (t+(j+1:ℕ))) = U (t+1) := by
    rw [h.step _ _ (hadd _ _ ht),Nat.cast_succ,add_comm (j:ℂ),← add_assoc]
    exact hh _ le_rfl _ (ha _ ht)
  let T (t : ℂ) := gₙ (j+1) (t+(j+1:ℕ))
  have ht : AnalyticOnNhd ℂ T Ω := fun t hx =>
    (h.analytic _ _ (hadd _ _ hx)).comp (f := fun x => x+((j+1:ℕ):ℂ))
      (analyticAt_id.fun_add analyticAt_const)
  refine ⟨j,fun t hx => ⟨h₁ t hx,?_⟩⟩
  intro heq
  have hr : F (U t) ∈ regular_values := by
    rw [d.end_eq _ (h.incoming hx),← h.start]
    exact off_post (h.avoids 0 (ha _ hx))
  obtain ⟨W,hW,hI⟩ := (exists_injOn_nhds_iff_deriv_ne_zero
    (hs.hol _ (d.right (h.incoming hx)))).mpr (hs.derivative (d.right (h.incoming hx)) hr)
  have he : T =ᶠ[𝓝 t] U := by
    have hl : Tendsto T (𝓝 t) (𝓝 (U t)) := by rw [← heq]; exact (ht _ hx).continuousAt
    filter_upwards [h.op.eventually_mem hx,hl hW,
      (d.incoming _ (h.incoming hx)).continuousAt hW] with z hz ht' hu'
    exact hI ht' hu' ((h₁ _ hz).trans (d.end_eq _ (h.incoming hz)).symm)
  have hEq := ht.eqOn_of_preconnected_of_eventuallyEq (d.incoming.mono h.incoming)
    hc.isPreconnected hx he
  have hg (i : ℕ) : AnalyticOnNhd ℂ (gₙ (i+1) ∘ (fun t => t+1)) Ω :=
    fun t ht => (h.analytic _ _ (ha _ ht)).comp (f := fun t => t+1)
      (analyticAt_id.fun_add analyticAt_const)
  have hl : (gₙ (j+1) ∘ (fun t => t+1)) =ᶠ[𝓝 (t+j)] gₙ j := by
    have hlim : Tendsto (fun x : ℂ => x-j) (𝓝 (t+j)) (𝓝 t) := by
      simpa using (show Continuous (fun x : ℂ => x-j) by fun_prop).tendsto (t+j)
    filter_upwards [hlim.eventually (h.op.eventually_mem hx)] with z hz
    have e := (hEq hz).trans (hh j le_rfl _ hz).symm
    simpa only [T,comp_apply,Nat.cast_succ,← add_assoc,sub_add_cancel] using e
  obtain ⟨x,hx',hx''⟩ := Nat.find_spec hex
  exact hx'' ((hg j).eqOn_of_preconnected_of_eventuallyEq (h.analytic j)
    h.connected (hadd j _ hx) hl hx')

theorem MarkedTower.departure (h : MarkedTower F D Y U L Ω gₙ u w k)
    (d : PassageCharts F D Y U L A₀) (hs : Sheet F D) (hc : Convex ℝ Ω)
    (ha : ∀ t ∈ Ω, t + 1 ∈ Ω) (hb : ∃ n : ℕ, gₙ (n+1) (u+1) ≠ gₙ n u) :
    ∃ j : ℕ, ∀ t ∈ Ω, F (gₙ (j+1) (t+(j+1:ℕ))) = U (t+1) ∧
      gₙ (j+1) (t+(j+1:ℕ)) ≠ U t :=
  MarkedTower.departure_planar h d hs.planar hc ha hb

end LeanLibrary.EscapePaths
