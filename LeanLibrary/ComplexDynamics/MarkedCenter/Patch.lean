module

public import LeanLibrary.ComplexDynamics.MarkedCenter.Cost
public import LeanLibrary.ComplexDynamics.InnerMultiplier.Result

/-! MarkedCenter — Patch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedCenter

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

def phase (n : ℕ) (g : ℂ → ℂ) (w : ℂ) := (n:ℂ)-(g w)⁻¹

theorem in_patch (hr : r < 1) (hw : w ∈ patch r) : w ∈ disk ∨ w = 1 := by
  rcases hw with hw|⟨t,ht,rfl⟩
  · exact Or.inl (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hr))
  rcases ht.2.eq_or_lt with rfl|hu
  · simp
  left
  apply mem_ball_zero_iff.mpr
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact hu

theorem phase_regular (hr : r < 1)
    (h₀ : param (root n) ∉ D) (hg : Inside (n+1) D (root n) g) (hu : ∀ w ∈ patch r, g w ≠ 0) :
    ContinuousOn (phase n g) (patch r) ∧ InjOn (phase n g) (patch r) ∧
      phase n g 1 = -1 ∧ ∀ w, angle n (phase n g w) = g w := by
  have he : phase n g 1 = -1 := by rw [phase,hg.anchor,root,inv_inv];ring
  have hm (w) : angle n (phase n g w) = g w := by rw [angle,phase,sub_sub_cancel,inv_inv]
  refine ⟨?_,?_,he,hm⟩
  · intro w hw
    have hc : ContinuousAt g w := (in_patch hr hw).elim
      (fun hv => (hg.analytic _ hv).continuousAt) (fun h => h.symm ▸ hg.at_one)
    exact (continuousAt_const.sub (hc.inv₀ (hu _ hw))).continuousWithinAt
  have hs : ∀ x ∈ disk, g x ≠ g 1 := by
    intro x hx hh
    have hp := hg.physical x hx
    rw [hh,hg.anchor] at hp
    exact h₀ hp.1
  intro x hx y hy he
  have hh : g x = g y := by rw [← hm x,← hm y,he]
  rcases in_patch hr hx with hl|rfl <;> rcases in_patch hr hy with hr|rfl
  · exact hg.injective hl hr hh
  · exact False.elim (hs x hl hh)
  · exact False.elim (hs y hr hh.symm)
  · rfl

theorem locations (hn : 0 < n)
    (hs : Step 1 (n+1) mainCardioid (entry n) (D,param (root n))) :
    D ⊆ RotationSheets.outside ∧ param (root n) ∈ RotationSheets.outside ∧
      param (root n) ∉ D := by
  have he := hs
  rw [← entry_den] at he
  obtain ⟨S,f,e,_,hi,hx⟩ := containing_sheet Nat.one_pos
    (θ := entry n) (by rw [entry_den];omega) he
  refine ⟨hi.trans e.domain,e.domain hx,?_⟩
  have ho : IsOpen D := by
    obtain ⟨c,_,hh⟩ := hs.1
    change D = connectedComponentIn (hyperbolicOfPeriod (1*(n+1))) c at hh
    rw [hh,locus_eq]
    exact (locus_open _).connectedComponentIn
  intro ht
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hs.2.1.1 D (ho.mem_nhds ht)
  exact (e.domain (hi hz)).1.2 hz'

theorem patch_connected (hr : 0 ≤ r) : IsConnected (patch r) :=
  (isConnected_closedBall hr).union
    ⟨0,mem_closedBall_self hr,0,left_mem_Icc.mpr zero_le_one,ofReal_zero⟩
      ((isConnected_Icc zero_le_one).image _ continuous_ofReal.continuousOn)

end LeanLibrary.MarkedCenter
