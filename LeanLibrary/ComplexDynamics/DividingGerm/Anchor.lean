module

public import LeanLibrary.ComplexDynamics.DividingGerm.Coordinate

/-! DividingGerm — Anchor. -/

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

theorem left_to_right {F : ℂ → ℂ}
    (hf : AnalyticAt ℂ F a) (hg : AnalyticAt ℂ G (F a)) (he : G ∘ F =ᶠ[𝓝 a] id) :
    F ∘ G =ᶠ[𝓝 (F a)] id := by
  have ha : G (F a) = a := he.eq_of_nhds
  have hb : AnalyticAt ℂ F (G (F a)) := by rwa [ha]
  apply ((hb.comp hg).frequently_eq_iff_eventually_eq analyticAt_id).mp
  rw [frequently_nhdsWithin_iff]
  apply (hf.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({a} : Set ℂ)ᶜ))).frequently
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with x hx hx'
  change G (F x) = x at hx'
  exact ⟨congrArg F hx', fun e => hx (hx'.symm.trans ((congrArg G e).trans ha))⟩

/-- Two-sided germ of the physical parameter chart at the next
attachment. No choice of a particular point of the orbit is imposed. -/
theorem anchor (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (hn : Node (p i) (H i) ρ P) (ha : (θ i:ℂ) ∈ ball 0 ρ)
    (ht : ‖turnLog (θ i)‖ ≤ 1) :
    (param ∘ P) (θ i) = r i ∧
    ((param ∘ P) ∘ coordinate S i) =ᶠ[𝓝 (r i)] id ∧
    coordinate S i ∘ (param ∘ P) =ᶠ[𝓝 (θ i:ℂ)] id ∧
    levelMultiplier S i ∘ (param ∘ P) =ᶠ[𝓝 (θ i:ℂ)] turn := by
  obtain ⟨b,G,hg,he,he'⟩ := attached h hn ha
  have h₀ : (param ∘ P) (θ i) = r i := he'.eq_of_nhds.trans he
  have hc := coordinate_root S i ht
  have hu : levelMultiplier S i (r i) = exp (turnLog (θ i)) := (S i).data.angle
  have hf := coordinate_analytic h le_rfl (copy_mem S i) (by rwa [hu,small_log ht])
  have htend := hf.continuousAt.tendsto
  rw [hc] at htend
  have hl : (param ∘ P) ∘ coordinate S i =ᶠ[𝓝 (r i)] id :=
    (he'.comp_tendsto htend).trans (((coordinate_turn h le_rfl (copy_mem S i)).fun_comp G).trans
      (inverse_germ h S i hg he))
  have hp := (param_analytic _).comp (hn.analytic _ ha)
  have hr := left_to_right hf (G := param ∘ P) (by rwa [hc]) hl
  rw [hc] at hr
  have hv := hp.continuousAt.tendsto
  rw [h₀] at hv
  exact ⟨h₀,hl,hr,((coordinate_turn h le_rfl (copy_mem S i)).symm.comp_tendsto hv).trans
    (hr.fun_comp turn)⟩

end LeanLibrary.DividingGerm
