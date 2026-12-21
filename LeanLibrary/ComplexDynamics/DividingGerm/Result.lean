module

public import LeanLibrary.ComplexDynamics.DividingGerm.Terminal

/-! DividingGerm — Result. -/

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

/-- The actual previous multiplier is read from the same small logarithm
as the parameter. This also covers a parent of period one. -/
theorem parent (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    {F : ℕ → ℂ → ℂ} {U : ℂ → ℂ} (d : Charts p H θ F ρ (i+1) j)
    (hij : i+1 ≤ j) (hn : Node (p i) (H i) ρ (F i))
    (ht : Transition (F i) (F (i+1)) U (θ i) ρ)
    (hr : radius S (i+1) j < ‖kappa‖*ρ) (hz : z ∈ levelLocus S j) :
    levelMultiplier S i z = turn (U (coordinate S (i+1) z)) := by
  have ha : (θ i:ℂ) ∈ ball 0 ρ := ht.base ▸ ht.inside (mem_ball_self d.pos)
  have he := (anchor h S hn ha (short d.small ha)).2.2.2
  have hv := analytic_multiplier (S := S) h (le_refl i)
  have hu := advance h (d.nodes (i+1) le_rfl hij) ht d.pos le_rfl hv
    (turn_jet.1.mono (subset_univ _)) he
    (show (θ (i+1):ℂ) ∈ upper ρ from ⟨d.angles _ le_rfl hij,by simp⟩)
  have ht' : AnalyticOnNhd ℂ (turn ∘ U) (ball 0 ρ) :=
    fun u hu' => (turn_jet.1 _ (mem_univ _)).comp (ht.analytic u hu')
  exact (d.whole h hij (analytic_multiplier (S := S) h (Nat.le_succ i)) ht' hu hr hz).eq_of_nhds

/-- If a full last copy lies in the range of an inverse, identify its
logarithm without any prior smallness hypothesis. -/
theorem enter (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (hn : Node (p i) (H i) ρ P) (ha : (θ i:ℂ) ∈ ball 0 ρ)
    (ht : ‖turnLog (θ i)‖ ≤ 1) {u : ℂ → ℂ}
    (hu : AnalyticOnNhd ℂ u (levelLocus S i))
    (hinv : (param ∘ P) ∘ u =ᶠ[𝓝 (r i)] id) (he : u (r i) = (θ i:ℂ)) :
    ∀ c ∈ levelLocus S i, turn ∘ u =ᶠ[𝓝 c] levelMultiplier S i := by
  have htend := (hu _ (copy_mem S i)).continuousAt.tendsto
  rw [he] at htend
  have hh := (anchor h S hn ha ht).2.2.2
  have hg : turn ∘ u =ᶠ[𝓝 (r i)] levelMultiplier S i :=
    (hh.symm.comp_tendsto htend).trans (hinv.fun_comp (levelMultiplier S i))
  have hA : AnalyticOnNhd ℂ (turn ∘ u) (levelLocus S i) :=
    fun x hx => (turn_jet.1 _ (mem_univ _)).comp (hu x hx)
  exact fun _ hx => continue_germ (copy_connected S i).isPreconnected hA
    (analytic_multiplier h le_rfl) (copy_mem S i) hg hx

end LeanLibrary.DividingGerm
