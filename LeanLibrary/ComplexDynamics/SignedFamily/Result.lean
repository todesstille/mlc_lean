module

public import LeanLibrary.ComplexDynamics.SignedFamily.Left

/-! One pair of operators for both sectors, with a single loss of width. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedFamily

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.SampleContinuation LeanLibrary.MovingFlight
open LeanLibrary.HolomorphicCollar
open LeanLibrary.FamilyReturn LeanLibrary.SectorReflection
open LeanLibrary.ReflectedLift
open scoped ComplexConjugate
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
variable {δ μ : ℝ} {Ω : ℂ → Set ℂ} {Φ : ℂ → ℂ → ℂ}
variable {op : Operator}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

theorem sign_pieces (fp : Inputs F Ω A S δ) (hp : p ∈ S) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ S ∧ (Right A U ∨ Left A U) := by
  have hn := (fp.sectorial p hp).1
  have hs := (fp.sectorial p hp).2
  have ht := Complex.continuous_re.continuousAt.comp (fp.angle p hp).continuousAt
  have he : (A p).re ≠ 0 := by
    intro he
    rw [he,abs_zero] at hs
    exact hn (Complex.ext he (abs_nonpos_iff.mp hs))
  rcases he.lt_or_gt with h|h
  · obtain ⟨U,hu,ho,hp'⟩ := _root_.mem_nhds_iff.mp
      (inter_mem (fp.domain.mem_nhds hp) (ht.preimage_mem_nhds (gt_mem_nhds h)))
    refine ⟨U,ho,hp',fun _ hq => (hu hq).1,Or.inr ?_⟩
    intro q hq
    have hh : (A q).re < 0 := (hu hq).2
    simpa only [abs_of_neg hh] using (fp.sectorial q (hu hq).1).2
  obtain ⟨U,hu,ho,hp'⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (fp.domain.mem_nhds hp) (ht.preimage_mem_nhds (lt_mem_nhds h)))
  refine ⟨U,ho,hp',fun _ hq => (hu hq).1,Or.inl ?_⟩
  intro q hq
  have hh : 0 < (A q).re := (hu hq).2
  simpa only [abs_of_pos hh] using (fp.sectorial q (hu hq).1).2

theorem signed (d : RightOperator op l μ C δ) (fp : Inputs F Ω A S δ)
    (hw : ∀ p ∈ S, turn (A p) ∈ FixedPointSplitting.window) (hs : Sign s) :
    Returns F Ω A S (fun p => base op (F p) (Ω p) (A p) s)
      (fun p => coordinate op (F p) (Ω p) (A p) s)
      (fun p => -angle (F p) (A p) s) l μ C := by
  apply glue fp.domain
  intro p hp
  obtain ⟨U,ho,hp',hu,hr⟩ := sign_pieces fp hp
  have fq := restrict_input fp ho hu
  refine ⟨U,hp',?_⟩
  rcases hr with hr|hl
  · have hh (q) (hq : q ∈ U) := SectorAtlas.positive (fq.sectorial _ hq).1 (hr q hq)
    exact patch (d.returns fq hr hs) (fun q hq => (ite_eq_left (hh q hq)).symm)
      (fun q hq => (ite_eq_left (hh q hq)).symm) (fun _ _ => rfl)
  have hh (q) (hq : q ∈ U) : ¬ 0 < (A q).re := by linarith [hl q hq,abs_nonneg (A q).im]
  exact patch (left_returns d fq hl (fun q hq => hw q (hu hq)) hs)
    (fun q hq => (ite_eq_right (hh q hq)).symm) (fun q hq => (ite_eq_right (hh q hq)).symm) (fun _ _ => rfl)

theorem operators :
    ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ μ : ℝ, ∃ δ > 0, ∃ G Φ : Operator,
      ∀ {F Ω A S}, Inputs F Ω A S δ → ∀ s, Sign s →
        Returns F Ω A S (fun p => G (F p) (Ω p) (A p) s)
          (fun p => Φ (F p) (Ω p) (A p) s)
          (fun p => -angle (F p) (A p) s) l μ C := by
  obtain ⟨C,hC,h⟩ := right_operators
  obtain ⟨e,he,hwin⟩ := window_radius
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl
  intro μ
  obtain ⟨δ,hδ,op,d⟩ := hl μ
  refine ⟨min δ e,by positivity,base op,coordinate op,?_⟩
  intro F Ω A S fp s hs
  exact signed d {fp with small := fun _ hp => ball_subset_ball (min_le_left δ e) (fp.small hp)}
    (fun _ hp => hwin (ball_subset_ball (min_le_right δ e) (fp.small hp))) hs

end LeanLibrary.SignedFamily
