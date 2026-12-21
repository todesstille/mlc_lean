module

public import LeanLibrary.ComplexDynamics.LocatedReturn.Result

/-! Uniformity along a converging family. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.UniformReturn

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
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

variable {Y : ℕ → ℂ → ℂ} {b₀ : ℕ → ℝ}

/-- Once the parabolic limit is fixed, a single depth works eventually. -/
theorem along_limit (hf : Based f S) (hs : Sign s) (hH : 10^13 ≤ H)
    (ha : Tendsto α atTop (𝓝 0)) (ht : Tendsto (fun i => (α i)⁻¹.re) atTop atTop)
    (hb : Tendsto b₀ atTop atTop)
    (b : Family f S criticalValue (fun i => twist (g i) (turn (α i))) M T)
    (h₀ : ∀ i, g i 0 = 0)
    (h₁ : ∀ i, Ready (g i) (T i) (α i) (Y i) (b₀ i) r n H) :
    ∃ l : ℕ, n ≤ l ∧ 10*r ≤ (l:ℝ) ∧
      ∀ᶠ i in atTop, Good (g i) (T i) (α i) s (Y i) (b₀ i) l := by
  obtain ⟨A,j,g',G,J,d⟩ := SheetVertex.charts hf
  have hz : Reference f (physical j) :=
    ⟨d.physical_map,fun _ hw => physical_safe hf.base d.tilted d.chart hw⟩
  have hu := Eventually.of_forall (f := atTop) fun i => (h₁ i).data.2.1
  have u := PetalLimit.from_normalized hf hz hb b
    (Eventually.of_forall fun i => (h₁ i).data.1) hu
  have hd : ∀ᶠ k : ℕ in atTop, n ≤ depth k ∧ 10*r ≤ (depth k:ℝ) := by
    filter_upwards [eventually_ge_atTop n,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (10*r))] with k hk hkr
    unfold depth
    exact ⟨by omega,by push_cast;linarith⟩
  obtain ⟨k,dk,hk,hr⟩ := ((CompactDiagram.diagrams d hs H).and hd).exists
  have ho := HighOverlap.overlap d hs hH k
  have hbig := ht.eventually (eventually_ge_atTop (10000*(r+depth k)))
  have hm := SourceMotion.moving_map b (hf.contains (mem_ball_self (by norm_num)))
  have loc := located_reentry hf.base ha hm (hbig.mono fun i hi => (h₁ i).prepare hr hi)
  have hc := finite_part dk ho u b hu (Eventually.of_forall h₀) loc
  refine ⟨depth k,hk,hr,?_⟩
  filter_upwards [hc,hbig] with i hi ht'
  obtain ⟨E,hc,he⟩ := hi
  exact (h₁ i).finish hs hk hr ht' hc he

end LeanLibrary.UniformReturn
