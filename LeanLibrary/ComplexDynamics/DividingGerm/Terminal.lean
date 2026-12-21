module

public import LeanLibrary.ComplexDynamics.DividingGerm.Transition

/-! DividingGerm — Terminal. -/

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

/-- The angular radius may be reduced once for the whole tower. -/
structure Charts (p : ℕ → ℕ) (H : ℕ → Set ℂ) (θ : ℕ → ℚ)
    (F : ℕ → ℂ → ℂ) (ρ : ℝ) (i j : ℕ) : Prop where
  pos : 0 < ρ
  small : ‖kappa‖*ρ ≤ 1
  nodes : ∀ l, i ≤ l → l ≤ j → Node (p l) (H l) ρ (F l)
  steps : ∀ l, i ≤ l → l < j → ∃ U, Transition (F l) (F (l+1)) U (θ l) ρ
  angles : ∀ l, i ≤ l → l ≤ j → (θ l:ℂ) ∈ ball 0 ρ

variable {F : ℕ → ℂ → ℂ}

theorem short (hr : ‖kappa‖*ρ ≤ 1) (hz : z ∈ ball 0 ρ) :
    ‖kappa*z‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg kappa)).trans hr

/-- At the final root, recover the original observable in terms of
the principal logarithm of the original dividing cycle. -/
theorem Charts.terminal (d : Charts p H θ F ρ i j)
    (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (hij : i ≤ j) {v A : ℂ → ℂ} (hv : AnalyticOnNhd ℂ v (levelLocus S i))
    (ha : AnalyticOnNhd ℂ A (ball 0 ρ))
    (he : v ∘ (param ∘ F i) =ᶠ[𝓝 (θ i:ℂ)] A) :
    v =ᶠ[𝓝 (r j)] A ∘ coordinate S i := by
  obtain ⟨V,_,hm,hobs⟩ := along h S hij d.pos d.nodes d.steps d.angles
  have hi := d.angles i le_rfl hij
  have hj := d.angles j hij le_rfl
  have hs : ‖turnLog (θ j)‖ ≤ 1 := short d.small hj
  have h₀ := (anchor h S (d.nodes i le_rfl hij) hi (short d.small hi)).2.2.2
  have h₁ := (anchor h S (d.nodes j hij le_rfl) hj hs).2.1
  have h₂ := hobs _ _ (analytic_multiplier (S := S) h (le_refl i))
    (turn_jet.1.mono (subset_univ _)) h₀
  have hu : levelMultiplier S j (r j) = exp (turnLog (θ j)) := (S j).data.angle
  have ht := (coordinate_analytic h le_rfl (copy_mem S j) (by rwa [hu,small_log hs])).continuousAt.tendsto
  rw [coordinate_root S j hs] at ht
  have hx : levelMultiplier S i =ᶠ[𝓝 (r j)] turn ∘ (V ∘ coordinate S j) :=
    (h₁.symm.fun_comp (levelMultiplier S i)).trans (h₂.comp_tendsto ht)
  have hc : coordinate S i =ᶠ[𝓝 (r j)] V ∘ coordinate S j := by
    filter_upwards [hx,ht.eventually (isOpen_ball.mem_nhds hj)] with c hμ hb
    change levelMultiplier S i c = exp (kappa*V (coordinate S j c)) at hμ
    rw [coordinate,hμ,small_log (short d.small (hm hb))]
    exact mul_div_cancel_left₀ _ (norm_pos_iff.mp kappa_pos)
  exact ((h₁.symm.fun_comp v).trans ((hobs _ _ hv ha he).comp_tendsto ht)).trans
    (hc.symm.fun_comp A)

theorem Charts.whole (d : Charts p H θ F ρ i j)
    (h : SatelliteChain p H θ r) (hij : i ≤ j) {v A : ℂ → ℂ}
    (hv : AnalyticOnNhd ℂ v (levelLocus S i))
    (ha : AnalyticOnNhd ℂ A (ball 0 ρ))
    (he : v ∘ (param ∘ F i) =ᶠ[𝓝 (θ i:ℂ)] A)
    (hr : radius S i j < ‖kappa‖*ρ) (hz : z ∈ levelLocus S j) :
    v =ᶠ[𝓝 z] A ∘ coordinate S i := by
  have hs : AnalyticOnNhd ℂ (coordinate S i) (levelLocus S j) :=
    fun _ hx => coordinate_analytic h hij hx ((point_le h hij hx).trans (hr.le.trans d.small))
  have hm : MapsTo (coordinate S i) (levelLocus S j) (ball 0 ρ) := by
    intro x hx
    rw [mem_ball_zero_iff,coordinate,norm_div,div_lt_iff₀ kappa_pos,mul_comm]
    exact (point_le h hij hx).trans_lt hr
  exact continue_germ (copy_connected S j).isPreconnected (hv.mono (level_nesting h S hij))
    (ha.comp hs hm) (copy_mem S j) (d.terminal h S hij hv ha he) hz

theorem Charts.parameter (d : Charts p H θ F ρ i j)
    (h : SatelliteChain p H θ r) (hij : i ≤ j)
    (hr : radius S i j < ‖kappa‖*ρ) (hz : z ∈ levelLocus S j) :
    param (F i (coordinate S i z)) = z :=
  (d.whole h hij (v := id) (A := param ∘ F i) (fun _ _ => analyticAt_id)
    (fun u hu => (param_analytic _).comp ((d.nodes i le_rfl hij).analytic u hu))
    EventuallyEq.rfl hr hz).eq_of_nhds.symm

end LeanLibrary.DividingGerm
