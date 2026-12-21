module

public import LeanLibrary.ComplexDynamics.UniformChildSlope.Mark

/-! UniformChildSlope — Choice. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.UniformChildSlope
open LeanLibrary.CalibratedPanel
open LeanLibrary.CommonPetal LeanLibrary.CoherentPanel

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SampleContinuation LeanLibrary.MovingFlight
open LeanLibrary.HolomorphicCollar
open LeanLibrary.MarkedAtlas LeanLibrary.MovingMark
open LeanLibrary.SectorAtlas LeanLibrary.SignedOrbit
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

variable {F G h₀ : ℂ → ℂ → ℂ} {A y₀ : ℂ → ℂ} {p q : ℂ} {D₀ r₀ R₀ η : ℝ}
variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {E P : Label → ℂ → ℂ} {S V : Set ℂ} {l : ℕ} {K H C : ℝ} {M : ℕ → ℂ → ℂ} {T : ℕ → Set ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

open LeanLibrary.FamilyReturn
variable {d : Profile} {φ : ℂ → ℂ} {δ μ : ℝ} {Ω : ℂ → Set ℂ}

/-- Strengthen the calibrated construction by fixing the transverse
tolerance and marking time before both the accuracy and the width. -/
theorem prescribe_fixed (hρ : 0 < ρ) (hr : ρ ≤ 1/32) :
    ∃ J : ℕ, ∃ D R : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ allowance →
      ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ M : ℝ, ∃ δ > 0, ∃ d : Profile,
        d.J = J ∧ d.ρ = ρ ∧ d.D = D ∧ d.R = R ∧ Fine d l M C δ ε := by
  obtain ⟨D₀,r₀,R₀,η,D,R,q⟩ := parameters hρ hr
  obtain ⟨J,hJ⟩ := fixed_mark q
  refine ⟨J,D,R,?_⟩
  intro ε hε hε'
  obtain ⟨L,C₀,hC,d,hd,hd',htr⟩ := hJ ε hε hε'
  let C := max C₀ (1+reserve R D)
  have hc : C₀ ≤ C := le_max_left ..
  have hr : 1+reserve R D ≤ C := le_max_right ..
  have hj : 0 ≤ (J:ℝ) := Nat.cast_nonneg _
  obtain ⟨r,n,c⟩ := budget R C J
  obtain ⟨e,he,hwin⟩ := Metric.mem_nhds_iff.mp
    (CriticalInverse.window_open.mem_nhds zero_window)
  let H := threshold D n (markSize J)
  let d₀ : Profile := ⟨D₀,r₀,R₀,η,ρ,D,R,J,n,H,C⟩
  have hh : 10^13 ≤ H := c.peak (q.setup.size.le.trans q.exclusion)
  refine ⟨C+J+4,by linarith,?_⟩
  filter_upwards [MarkedAtlas.uniform r n hh,eventually_ge_atTop n] with l hl hln
  obtain ⟨δ₀,hδ₀,hu⟩ := hl
  intro M
  let A := max (10000*(r+l)) (max (64*(D+2*(n:ℝ)+2))
    (max (C+J+4+max M (l+3)) (C+((L+J+2:ℕ):ℝ)+2)))
  obtain ⟨δ,hδ,_,hT⟩ := q.radius A
  refine ⟨min δ (min d (min (e/60) δ₀)),by positivity,d₀,rfl,rfl,rfl,rfl,q,
    le_trans (min_le_of_right_le (min_le_left _ _)) hd',?_⟩
  intro h S hb a ha hn hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (show dist a 0 < δ ∧ dist a 0 < d ∧ dist a 0 < e/60 ∧
      dist a 0 < δ₀ by simpa only [mem_ball,lt_min_iff] using ha)
  obtain ⟨_,ht,hA⟩ := hT a (mem_ball.mpr h₁) hn hs
  obtain ⟨hw,hcl,hmb,hN⟩ := (show 10000*(r+l) ≤ a⁻¹.re ∧ 64*(D+2*(n:ℝ)+2) ≤ a⁻¹.re ∧
      C+J+4+max M (l+3) ≤ a⁻¹.re ∧ C+((L+J+2:ℕ):ℝ)+2 ≤ a⁻¹.re by
    simpa only [A,max_le_iff] using hA)
  let B := a⁻¹.re-(C+J+3)
  have hlB : (l:ℝ)+3 ≤ B := by unfold B;linarith [le_max_right M ((l:ℝ)+3)]
  have hB : 3 ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) l]
  refine ⟨ht,by linarith [le_max_left M ((l:ℝ)+3)],fits_some (C := C) (by unfold B at hB;linarith),?_⟩
  rintro N ⟨hlow,hup⟩
  change a⁻¹.re-C-2 < (N:ℝ) at hlow
  change (N:ℝ) < a⁻¹.re-C at hup
  have hL : L+J+2 ≤ N := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  have hlen : (N:ℝ)+reserve R D ≤ a⁻¹.re := by linarith
  refine ⟨hlen,?_⟩
  have hsmall : a ∈ ball (0:ℂ) r₀ := ball_subset_ball hd' (mem_ball.mpr h₂)
  obtain ⟨_,_,t,hm,hZ⟩ := htr hb.base (mem_ball.mpr h₂) hn hs
    (show L ≤ N by omega) (by linarith) (show 1 ≤ B by linarith) (by unfold B;linarith)
  intro Z hL
  obtain ⟨g,j,hg,hj,heq⟩ := hL.shape
  obtain ⟨U,hd,hU⟩ := hZ Z hL.toReference
  have hf := framed q c hb hsmall hn hs ht (by linarith [Nat.cast_nonneg (α := ℝ) l]) hcl hlow.le (by omega)
    hlen rfl hB hm hd hU
  have clear : Clear h a B U := by
    refine clear_of_comparison hb.base hg hj hB hU hd.angle ?_ ?_
    · apply hwin
      rw [dist_zero_right] at h₃
      exact mem_ball_zero_iff.mpr (by linarith [hf.ready.data.1.upper])
    · rw [← heq]
      exact fun _ hz => (hd.close hz).trans_le hε'
  intro s hsign
  have mk := hu h S a U B hb (mem_ball.mpr h₄) hn hs (by linarith) hf.ready s hsign
  obtain ⟨E,φ,hF,hφ,_,hsam⟩ := mk _ _ _ _ hf
  have hact := MarkedAtlas.active clear hb hF hφ
  rw [← show B-1 = a⁻¹.re-(C+J+4) by unfold B;ring]
  refine ⟨t,U,φ,⟨⟨hm,hact,hsam⟩,⟨by rwa [sub_add_cancel],by rw [sub_add_cancel];exact ⟨E,hF,hφ⟩⟩,
    by rw [sub_add_cancel];exact CalibratedPanel.compare hd⟩,?_,hln,r,hw,?_⟩
  · rw [sub_add_cancel]
    exact fun _ hz => hd.close hz
  rw [sub_add_cancel]
  exact hf

theorem prescribe (hρ : 0 < ρ) (hr : ρ ≤ 1/32) :
    ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ allowance →
      ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ M : ℝ, ∃ δ > 0, ∃ d : Profile,
        d.J = J ∧ d.ρ = ρ ∧ Fine d l M C δ ε := by
  obtain ⟨J,D,R,h⟩ := prescribe_fixed hρ hr
  refine ⟨J,?_⟩
  intro ε hp hu
  obtain ⟨C,hC,hc⟩ := h ε hp hu
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with l hl M
  obtain ⟨δ,hδ,d,hj,hs,_,_,hd⟩ := hl M
  exact ⟨δ,hδ,d,hj,hs,hd⟩

end LeanLibrary.UniformChildSlope
