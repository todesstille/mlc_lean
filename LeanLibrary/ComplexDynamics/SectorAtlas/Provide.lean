module

public import LeanLibrary.ComplexDynamics.SectorAtlas.Prepare

/-! Uniform realization of the constants for the analytic family, with a fixed deficit. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SectorAtlas

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.MarkedCut LeanLibrary.UniformReturn
open LeanLibrary.LocatedReturn LeanLibrary.CriticalInverse LeanLibrary.PetalExtension
open LeanLibrary.CompactReentry LeanLibrary.CompactDiagram
open LeanLibrary.HighOverlap LeanLibrary.BranchTransport LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

/-- The height and early depth are fixed before fixing the final return depth.
The width deficit is independent even of the desired minimum width. -/
theorem provide :
    ∃ C > 0, ∃ r n H, 10^13 ≤ H ∧ ∀ M : ℝ, ∃ δ > 0,
      ∀ h S, Based h S → ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re →
        let B := a⁻¹.re-C
        M ≤ B ∧ ∃ U, Ready h (source S a) a U B r n H ∧ Clear h a B U := by
  obtain ⟨D₀,r₀,R₀,η,D,R,q⟩ := parameters (by norm_num : (0:ℝ) < 1/32) le_rfl
  obtain ⟨J,L,C₀,hC,d,hd,hd',htr⟩ := uniform_transport q allowance_pos le_rfl
  let C := max C₀ (1+reserve R D)
  have hc : C₀ ≤ C := le_max_left ..
  have hr : 1+reserve R D ≤ C := le_max_right ..
  have hj : 0 ≤ (J:ℝ) := Nat.cast_nonneg _
  obtain ⟨r,n,c⟩ := budget R C J
  obtain ⟨e,he,hwin⟩ := Metric.mem_nhds_iff.mp
    (CriticalInverse.window_open.mem_nhds zero_window)
  refine ⟨C+J+3,by linarith,r,n,_,c.peak (q.setup.size.le.trans q.exclusion),?_⟩
  intro M
  let A := max (10000*r) (max (64*(D+2*(n:ℝ)+2))
    (max (C+J+3+max M 3) (C+((L+J+2:ℕ):ℝ))))
  obtain ⟨δ,hδ,_,hT⟩ := q.radius A
  refine ⟨min δ (min d (e/60)),by positivity,?_⟩
  intro h S hb a ha hn hs B
  obtain ⟨h₁,h₂,h₃⟩ := (show dist a 0 < δ ∧ dist a 0 < d ∧ dist a 0 < e/60 by
    simpa only [mem_ball,lt_min_iff] using ha)
  obtain ⟨_,ht,hA⟩ := hT a (mem_ball.mpr h₁) hn hs
  obtain ⟨hw,hcl,hmb,hN⟩ := (show 10000*r ≤ a⁻¹.re ∧ 64*(D+2*(n:ℝ)+2) ≤ a⁻¹.re ∧
      C+J+3+max M 3 ≤ a⁻¹.re ∧ C+((L+J+2:ℕ):ℝ) ≤ a⁻¹.re by
    simpa only [A,max_le_iff] using hA)
  have hB : 3 ≤ B := by unfold B;linarith [le_max_right M 3]
  let N := ⌊a⁻¹.re-C⌋₊
  have hL : L+J+2 ≤ N := Nat.le_floor (by linarith)
  have hlow : a⁻¹.re-C-2 ≤ (N:ℝ) := by
    unfold N;linarith [Nat.lt_floor_add_one (a⁻¹.re-C)]
  have hup : (N:ℝ) ≤ a⁻¹.re-C :=
    Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) (L+J+2)])
  have hsmall : a ∈ ball (0:ℂ) r₀ := ball_subset_ball hd' (mem_ball.mpr h₂)
  obtain ⟨_,_,t,hm,hZ⟩ := htr hb.base (mem_ball.mpr h₂) hn hs
    (show L ≤ N by omega) (by linarith) (show 1 ≤ B by linarith) (by unfold B;linarith)
  obtain ⟨_,j,_,_,_,d'⟩ := SheetVertex.charts hb
  obtain ⟨U,hd,hU⟩ := hZ (physical j)
    ⟨d'.physical_map,fun _ hz => physical_safe hb.base d'.tilted d'.chart hz⟩
  have hready := prepare q c hb hsmall hn hs ht hw hcl hlow (by omega)
    (by linarith) rfl hB hm hd hU
  refine ⟨by unfold B;linarith [le_max_left M 3],U,hready,
    clear_of_comparison hb.base d'.tilted d'.chart hB hU hd.angle ?_ fun _ hz => hd.close hz⟩
  apply hwin
  rw [dist_zero_right] at h₃
  exact mem_ball_zero_iff.mpr (by linarith [hready.data.1.upper])

end LeanLibrary.SectorAtlas
