module

public import LeanLibrary.ComplexDynamics.DividingGerm.Anchor

/-! DividingGerm — Transition. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DividingGerm

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks

open LeanLibrary.RotationTree LeanLibrary.BoundaryExtension LeanLibrary.HyperbolicBoundary
open LeanLibrary.ClosedComponents LeanLibrary.PrimitiveParameter LeanLibrary.NeutralCycles
open LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition LeanLibrary.NearParabolicFamily
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.LiftedFamily
open LeanLibrary.TwoWakeSides LeanLibrary.WakeBoundary LeanLibrary.MarkedWake
variable {G P : ℂ → ℂ} {ρ : ℝ} {a : ℂ}
open LeanLibrary.ComponentIntersections

theorem in_child (S : ∀ i, LevelSector p H θ r i)
    (hn : Node (p (i+1)) (H (i+1)) ρ P) :
    MapsTo (param ∘ P) (upper ρ) (levelLocus S i) := by
  obtain ⟨a,G,he,hg,hh⟩ := hn.physical
  intro t ht
  rw [← central_eq_level,hh ht]
  apply central_hit
  rw [he,← hg.image]
  exact ⟨turn t,closed_upper ht.2,rfl⟩

/-- A transition into the preceding rotation disk. The parameter
identity is needed only as a germ at zero. -/
structure Transition (P Q U : ℂ → ℂ) (α : ℚ) (ρ : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ U (ball 0 ρ)
  inside : MapsTo U (ball 0 ρ) (ball 0 ρ)
  base : U 0 = (α:ℂ)
  comp : (param ∘ Q) =ᶠ[𝓝 0] (param ∘ P) ∘ U

variable {Q U V A v : ℂ → ℂ}

theorem advance (h : SatelliteChain p H θ r)
    (hn : Node (p (j+1)) (H (j+1)) ρ Q)
    (ht : Transition P Q U (θ j) ρ) (hr : 0 < ρ) (hij : i ≤ j)
    (hv : AnalyticOnNhd ℂ v (levelLocus S i)) (ha : AnalyticOnNhd ℂ A (ball 0 ρ))
    (he : v ∘ (param ∘ P) =ᶠ[𝓝 (θ j:ℂ)] A) (hz : z ∈ upper ρ) :
    v ∘ (param ∘ Q) =ᶠ[𝓝 z] A ∘ U := by
  have h₀ : (0:ℂ) ∈ upper ρ := ⟨mem_ball_self hr,by simp⟩
  have hu := (ht.analytic 0 h₀.1).continuousAt.tendsto
  rw [ht.base] at hu
  have hb : v ∘ (param ∘ Q) =ᶠ[𝓝 0] A ∘ U :=
    (ht.comp.fun_comp v).trans (he.comp_tendsto hu)
  have hc : AnalyticOnNhd ℂ (param ∘ Q) (upper ρ) :=
    fun t h₁ => (param_analytic _).comp (hn.analytic t h₁.1)
  have hd : MapsTo (param ∘ Q) (upper ρ) (levelLocus S i) :=
    fun _ hx => level_nesting h S hij (in_child S hn hx)
  exact continue_germ (upper_convex ρ).isPreconnected (hv.comp hc hd)
    ((ha.comp ht.analytic ht.inside).mono inter_subset_left) h₀ hb hz

/-- Chart indices, roots and angle indices use the original satellite
tower convention. All observables are carried by the same map V. -/
theorem along (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    {F : ℕ → ℂ → ℂ} (hij : i ≤ j) (hr : 0 < ρ)
    (nodes : ∀ l, i ≤ l → l ≤ j → Node (p l) (H l) ρ (F l))
    (steps : ∀ l, i ≤ l → l < j → ∃ U, Transition (F l) (F (l+1)) U (θ l) ρ)
    (angles : ∀ l, i ≤ l → l ≤ j → (θ l:ℂ) ∈ ball 0 ρ) :
    ∃ V, AnalyticOnNhd ℂ V (ball 0 ρ) ∧ MapsTo V (ball 0 ρ) (ball 0 ρ) ∧
      ∀ v A : ℂ → ℂ, AnalyticOnNhd ℂ v (levelLocus S i) → AnalyticOnNhd ℂ A (ball 0 ρ) →
        (v ∘ (param ∘ F i) =ᶠ[𝓝 (θ i:ℂ)] A) →
          v ∘ (param ∘ F j) =ᶠ[𝓝 (θ j:ℂ)] A ∘ V := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨id,fun _ _ => analyticAt_id,mapsTo_id _,fun _ _ _ _ he => he⟩
  | succ j hij ih =>
    obtain ⟨V,hV,hv,hobs⟩ := ih (fun l hi hj => nodes l hi (by omega))
      (fun l hi hj => steps l hi (by omega)) (fun l hi hj => angles l hi (by omega))
    obtain ⟨U,hu⟩ := steps j hij (Nat.lt_succ_self _)
    refine ⟨V ∘ U,hV.comp hu.analytic hu.inside,hv.comp hu.inside,?_⟩
    intro v A h₁ h₂ h₃
    exact advance (A := A ∘ V) h (nodes (j+1) (by omega) le_rfl) hu hr hij h₁
      (h₂.comp hV hv) (hobs v A h₁ h₂ h₃) ⟨angles _ (by omega) le_rfl,by simp⟩

end LeanLibrary.DividingGerm
