module

public import LeanLibrary.ComplexDynamics.FullCopyMarks.Result

/-! Part I, §3.4. Anchoring an arbitrary physical chart at the subsequent root. -/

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

/-- The wake branch may choose a different point of the orbit from
the one used to construct the inverse multiplier map. -/
theorem landing (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (i : ℕ) (hg : Extends (p i) a G) (he : G (rotation (θ i)) = r i) :
    Landing (p i) a (r i) ((S i).f (r i)) (rotation (θ i)) := by
  have hp := all_positive h i
  have hl : ‖rotation (θ i)‖ = 1 := by rw [rotation,norm_exp];simp
  obtain ⟨w,hw,_⟩ := hg.boundary _ hl
  rw [he] at hw
  have hm := (S i).data.branch.exactPeriod (r i) (mem_insert _ _)
  have hv : value (p i) (r i,(S i).f (r i)) = rotation (θ i) := (S i).data.angle
  have hz : NeutralReturn (p i) (r i) ((S i).f (r i)) :=
    ⟨hp,by rw [← hm,iterate_minimalPeriod],by rw [hv,hl]⟩
  have hw' : NeutralReturn (p i) (r i) w := ⟨hp,hw.fixed,by rw [hw.mult,hl]⟩
  obtain ⟨j,_,hj⟩ := same_neutral_orbit hz hw'
  have hc : Continuous (shiftMark j) := continuous_fst.prodMk (joint_continuity j).1
  have ht := (shift_sheet hp a j).closure hc hw.mark
  change (r i,(quadraticMap (r i))^[j] w) ∈ closure (sheet (p i) a) at ht
  rw [← hj] at ht
  exact ⟨hw.edge,ht,hz.fixed,hv⟩

theorem inverse_germ (h : SatelliteChain p H θ r) (S : ∀ i, LevelSector p H θ r i)
    (i : ℕ) (hg : Extends (p i) a G) (he : G (rotation (θ i)) = r i) :
    G ∘ levelMultiplier S i =ᶠ[𝓝 (r i)] id := by
  have hl : ‖rotation (θ i)‖ = 1 := by rw [rotation,norm_exp];simp
  have hb := (landing_identification (all_positive h i) hg.inside hg.analytic hl
    (landing h S i hg he)).2.1
  have hμ : levelMultiplier S i (r i) = rotation (θ i) := (S i).data.angle
  have ha : AnalyticAt ℂ G (levelMultiplier S i (r i)) := by rw [hμ]; exact hb.analytic
  have hf := (S i).data.branch
  have ht : Tendsto (fun c => (c,(S i).f c)) (𝓝 (r i)) (𝓝 (r i,(S i).f (r i))) :=
    tendsto_id.prodMk_nhds (hf.analytic _ (mem_insert _ _)).continuousAt.tendsto
  have hr : r i ∈ frontier (sectorOpen S i) :=
    (show r i ∈ mandelbrotSet ∩ frontier (sectorOpen S i) by
      rw [sectorOpen,root_in_plane (S i).data.wake];rfl).2
  have hn : r i ∉ sectorOpen S i := by
    have hu := hr.2
    rwa [(show IsOpen (sectorOpen S i) from wake_open (S i).data.wake).interior_eq] at hu
  have hv := mem_closure_iff_frequently.mp hr.1
  apply ((ha.comp (analytic_multiplier h le_rfl _ (copy_mem S i))).frequently_eq_iff_eventually_eq
    analyticAt_id).mp
  rw [frequently_nhdsWithin_iff]
  apply (hv.and_eventually (ht.eventually hb.captures)).mono
  rintro c ⟨hc,hcap⟩
  have hx : c ≠ r i := fun e => hn (e ▸ hc)
  exact ⟨hcap hx (hf.exactPeriod c (Or.inr hc)),hx⟩

end LeanLibrary.DividingGerm
