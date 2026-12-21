module

public import LeanLibrary.ComplexDynamics.MarkedLogTransfer.Result

/-! Part I, §2. Radii of the actual dividing multipliers on full copies, including the neutral end. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FullCopyMarks

open Complex Function Set Filter Metric Topology


open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

/-- The distance to the nearest logarithm is continuous across the cut. -/
theorem continuous_radius (hz : z ≠ 0) : ContinuousAt (fun x => ‖log x‖) z := by
  have hn := norm_ne_zero_iff.mpr hz
  have hp : ContinuousAt (fun x : ℂ => Real.arccos (x.re / ‖x‖)) z :=
    Real.continuous_arccos.continuousAt.comp (continuous_re.continuousAt.div
      continuous_norm.continuousAt hn)
  have hl : ContinuousAt (fun x : ℂ => Real.log ‖x‖) z :=
    continuous_norm.continuousAt.log hn
  apply ((hl.pow 2).add (hp.pow 2)).sqrt.congr
  filter_upwards [eventually_ne_nhds hz] with x hx
  change Real.sqrt ((Real.log ‖x‖)^2+(Real.arccos (x.re/‖x‖))^2) = ‖log x‖
  simp only [← cos_arg hx,← Real.cos_abs x.arg,Real.arccos_cos (abs_nonneg _) (abs_arg_le_pi _),
    sq_abs]
  rw [← log_im,← log_re,← Real.sqrt_sq (norm_nonneg (log x)),← normSq_eq_norm_sq,
    normSq_apply,sq,sq]

theorem copy_mem (S : ∀ i, LevelSector p H θ r i) (i : ℕ) :
    r i ∈ levelLocus S i :=
  (return_locus_compact (S i).data.wake).2.2

theorem copy_compact (S : ∀ i, LevelSector p H θ r i) (i : ℕ) :
    IsCompact (levelLocus S i) :=
  (return_locus_compact (S i).data.wake).1

theorem copy_connected (S : ∀ i, LevelSector p H θ r i) (i : ℕ) :
    IsConnected (levelLocus S i) := by
  rw [← central_eq_level]; exact central_connected S i

theorem copy_inside (S : ∀ i, LevelSector p H θ r i) (i : ℕ) :
    levelLocus S i ⊆ sectorBody S i :=
  (return_locus_compact (S i).data.wake).2.1

theorem copy_branch (h : SatelliteChain p H θ r) (hij : i ≤ j) :
    levelLocus S j ⊆ insert (r i) (sectorOpen S i) := by
  intro c hc
  have hm := copy_inside S i (level_nesting h S hij hc)
  rw [sectorBody,wake_formula (S i).data.wake] at hm
  exact hm.imp_right fun h => h.2

theorem analytic_multiplier (h : SatelliteChain p H θ r) (hij : i ≤ j) :
    AnalyticOnNhd ℂ (levelMultiplier S i) (levelLocus S j) :=
  (S i).data.branch.multiplier.mono (copy_branch h hij)

theorem multiplier_range (h : SatelliteChain p H θ r) (hij : i ≤ j)
    (hz : z ∈ levelLocus S j) :
    levelMultiplier S i z ≠ 1 ∧ 1 ≤ ‖levelMultiplier S i z‖ := by
  have hm := copy_branch h hij hz
  refine ⟨(S i).data.branch.simple _ hm,?_⟩
  rcases hm with he|ho
  · subst z
    have e : levelMultiplier S i (r i) = rotation (θ i) := (S i).data.angle
    rw [e,rotation,norm_exp]
    simp
  · exact ((S i).data.branch.repelling z ho).le

theorem expands (h : SatelliteChain p H θ r) (hij : i < j)
    (hz : z ∈ levelLocus S j) : 1 < ‖levelMultiplier S i z‖ :=
  (finite_marks h S hij).expands _ (copy_inside S j hz)

end LeanLibrary.FullCopyMarks
