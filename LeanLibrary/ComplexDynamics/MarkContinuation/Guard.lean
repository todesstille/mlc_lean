module

public import LeanLibrary.ComplexDynamics.MarkContinuation.Continuation

/-! MarkContinuation — Guard. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkContinuation

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks


open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains LeanLibrary.ReturnRecognition
open LeanLibrary.LiftedFamily LeanLibrary.DigitChart LeanLibrary.RotationInverse
open LeanLibrary.LogarithmicRotation LeanLibrary.BlockFraction LeanLibrary.DividingGerm
open LeanLibrary.PhysicalDiskTower
variable {C δ K μ : ℝ} {l n : ℕ} {u b y A M : ℂ} {g f : ℂ → ℂ}
variable {L : List ℤ} {D : ℕ → ℂ → ℂ} {w : ℕ → List ℤ}

open LeanLibrary.ParentLogExpansion

theorem guard {t : ℝ} {A v P : ℂ → ℂ}
    (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (hn : Node (p i) (H i) δ P) (ha : (θ i:ℂ) ∈ ball 0 δ)
    (ht : ‖turnLog (θ i)‖ < t) (ht' : t ≤ 1) (hd : t < ‖kappa‖*δ)
    (hv : AnalyticOnNhd ℂ v (levelLocus S i))
    (hA : AnalyticOnNhd ℂ A (ball 0 δ))
    (he : v ∘ (param ∘ P) =ᶠ[𝓝 (θ i:ℂ)] A)
    (hb : ∀ c ∈ levelLocus S i, ∀ u ∈ ball 0 δ, ‖kappa*u‖ = t → v c ≠ A u) :
    radius S i i < t ∧ ∀ c ∈ levelLocus S i, v =ᶠ[𝓝 c] A ∘ coordinate S i := by
  have ht₀ := ht.le.trans ht'
  have hu : levelMultiplier S i (r i) = exp (turnLog (θ i)) := (S i).data.angle
  have ht₁ : ‖log (levelMultiplier S i (r i))‖ < t := by rwa [hu,small_log ht₀]
  have h₀ := anchor h S hn ha ht₀
  have hh := (coordinate_analytic h le_rfl (copy_mem S i)
    (ht₁.le.trans ht')).continuousAt.tendsto
  rw [coordinate_root S i ht₀] at hh
  have hg : v =ᶠ[𝓝 (r i)] A ∘ coordinate S i :=
    (h₀.2.1.symm.fun_comp v).trans (he.comp_tendsto hh)
  have hm (x : ℂ) (hx : ‖log (levelMultiplier S i x)‖ ≤ t) :
      coordinate S i x ∈ ball 0 δ := by
    rw [mem_ball_zero_iff,coordinate,norm_div,div_lt_iff₀ kappa_pos,mul_comm]
    exact hx.trans_lt hd
  have hx := continuation (copy_connected S i).isPreconnected
    (m := fun c => ‖log (levelMultiplier S i c)‖)
    (fun c hc => (continuous_radius (multiplier_ne h le_rfl hc)).comp
      (analytic_multiplier h le_rfl c hc).continuousAt)
    (fun c hc _ => hv c hc)
    (fun c hc hc' => (hA _ (hm c hc')).comp (coordinate_analytic h le_rfl hc (hc'.trans ht')))
    (copy_mem S i) ht₁ hg fun c hc heq => hb _ hc _ (hm c heq.le) (by rwa [kappa_coord])
  obtain ⟨x,hl,hr⟩ := (greatest h S (le_refl i)).1
  exact ⟨hr ▸ (hx x hl).1,fun c hc => (hx c hc).2⟩

/-- A direct form of the finite start. Any lower bound on the boundary
chord suffices. No global inverse on the copy is required. -/
theorem diameter_test {t : ℝ} {P : ℂ → ℂ}
    (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (hn : Node (p i) (H i) δ P) (ha : (θ i:ℂ) ∈ ball 0 δ)
    (ht : ‖turnLog (θ i)‖ < t) (ht' : t ≤ 1) (hd : t < ‖kappa‖*δ)
    (hb : ∀ u ∈ ball 0 δ, ‖kappa*u‖ = t →
      diam (levelLocus S i) < dist (param (P u)) (param (P (θ i)))) :
    radius S i i < t := by
  refine (guard (v := id) (A := param ∘ P) h S hn ha ht ht' hd (fun _ _ => analyticAt_id)
    (fun _ hu => (param_analytic _).comp (hn.analytic _ hu)) EventuallyEq.rfl ?_).1
  intro c hc u hu ht₀ he
  have ha' := (anchor h S hn ha (ht.le.trans ht')).1
  have hh := hb u hu ht₀
  change c = param (P u) at he
  change param (P (θ i)) = r i at ha'
  rw [← he, ha'] at hh
  exact hh.not_ge (dist_le_diam_of_mem (copy_compact S i).isBounded hc (copy_mem S i))

end LeanLibrary.MarkContinuation
