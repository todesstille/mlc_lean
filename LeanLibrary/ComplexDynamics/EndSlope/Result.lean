module

public import LeanLibrary.ComplexDynamics.EndSlope.Ends

/-! Asymptotic linearity of the starting strip at both fixed points. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.EndSlope

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable {d : ℕ → ℂ}

/-- A subsequent converging subsequence, for every subsequence, suffices. -/
theorem sublimit {E : Type*} [TopologicalSpace E] {u : ℕ → E} {x : E}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      Tendsto (fun n => u (σ (τ n))) atTop (𝓝 x)) : Tendsto u atTop (𝓝 x) := by
  intro V hV
  change ∀ᶠ n in atTop, u n ∈ V
  by_contra ht
  obtain ⟨σ,hσ,h'⟩ := extraction_of_frequently_atTop (not_eventually.mp ht)
  obtain ⟨τ,_,hτ⟩ := h σ hσ
  obtain ⟨n,hn⟩ := (show ∀ᶠ n in atTop, u (σ (τ n)) ∈ V from hτ hV).exists
  exact h' (τ n) hn

/-- The limit slope is one at zero and −β/α at the second fixed point.
The offset in the strip is allowed to vary along the sequence. -/
theorem slope (e : AtEnd h a d s b) (p : Passage h a D R ρ W) {v : ℕ → ℂ}
    (hv : Tendsto v atTop (𝓝 z)) (hz : z ∈ strip) :
    Tendsto (fun n => W (v n + d n) - W (d n)) atTop (𝓝 (b*z)) := by
  apply sublimit
  intro σ hσ
  have e' := e.subseq hσ
  obtain ⟨τ,hτ,ht⟩ := limit_subsequence p.control.start.chart p.control.start.slope
    e'.vertical (fun _ hz => e'.jump p hz)
  exact ⟨τ,hτ,ht z hz _ ((hv.comp hσ.tendsto_atTop).comp hτ.tendsto_atTop)⟩

end LeanLibrary.EndSlope
