module

public import LeanLibrary.ComplexDynamics.UniformReturn.Limit

/-! Simultaneous uniformity over the base class. -/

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

/-- The depths can even be prescribed arbitrarily far out, provided the angle and
width meet the corresponding conditions. No prescribed convergence rate for the
perturbation of the base map is required. -/
theorem simultaneous (r : ℝ) (n : ℕ) (hH : 10^13 ≤ H) :
    ∀ᶠ l : ℕ in atTop, ∀ h S a U B, Based h S → ‖a‖ ≤ 1/((l:ℝ)+1) →
      11000*(l:ℝ)+4 ≤ a⁻¹.re → (l:ℝ) ≤ B →
      Ready h (source S a) a U B r n H →
      ∀ s, Sign s → Good h (source S a) a s U B l := by
  by_contra hn
  obtain ⟨d,hd,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hbad
  choose h V a U B hb ha ht hw hr s hs hno using hbad
  have hd' : Tendsto (fun i => (d i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd.tendsto_atTop
  have ha' : Tendsto a atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd.tendsto_atTop)
      (fun i => norm_nonneg _) ha
  have ht' : Tendsto (fun i => (a i)⁻¹.re) atTop atTop :=
    tendsto_atTop_mono (fun i => by linarith [ht i,Nat.cast_nonneg (α := ℝ) (d i)]) hd'
  have hw' := tendsto_atTop_mono hw hd'
  obtain ⟨j,f,S,M,hj,hf,b⟩ := BaseLimit.subsequence ha' hb
  have aux {x : ℂ} (hx : Sign x) :=
    along_limit hf hx hH (ha'.comp hj.tendsto_atTop) (ht'.comp hj.tendsto_atTop)
      (hw'.comp hj.tendsto_atTop) b (fun i => (base_data (hb (j i)).base).zero)
      (fun i => hr (j i))
  obtain ⟨l₁,_,_,hp⟩ := aux (show Sign 1 from Or.inl rfl)
  obtain ⟨l₂,_,_,hm⟩ := aux (show Sign (-1) from Or.inr rfl)
  obtain ⟨i,hi,hi',hl⟩ := (hp.and (hm.and
    ((hd.comp hj).tendsto_atTop.eventually (eventually_ge_atTop (max l₁ l₂))))).exists
  apply hno (j i)
  rcases hs (j i) with e|e <;> rw [e]
  · exact hi.extend (hb _) (le_trans (le_max_left ..) hl) (ht _)
  · exact hi'.extend (hb _) (le_trans (le_max_right ..) hl) (ht _)

end LeanLibrary.UniformReturn
