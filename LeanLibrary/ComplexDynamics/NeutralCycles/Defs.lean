module

public import LeanLibrary.ComplexDynamics.PairedContraction.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.NeutralCycles

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter LeanLibrary.PairedContraction

/-- A pushforward identity up to a single correction at the critical value. -/
def Defect (c : ℂ) (P : Set ℂ) (H : ℂ → ℂ) (A : ℂ) : Prop :=
  ∀ w : ℂ, w ≠ 0 → quadraticMap c w ∉ P →
    (2*w)^2 * (H (quadraticMap c w) - A / (quadraticMap c w - c)) = H w + H (-w)

def Principal (a : ℂ) (H : ℂ → ℂ) : Prop :=
  Tendsto (fun w => (w-a) * H w) (𝓝[≠] a) (𝓝 1) ∨
  Tendsto (fun w => (w-a)^2 * H w) (𝓝[≠] a) (𝓝 1)

structure Witness (c a : ℂ) (P : Set ℂ) (D : ℝ → ℝ → Set ℂ)
    (H : ℂ → ℂ) (A : ℂ) : Prop where
  cuts : CutFamily c P D
  analytic : AnalyticOnNhd ℂ H Pᶜ
  growth : Growth D H
  pole : Principal a H
  push : Defect c P H A

def orbitSet (c a : ℂ) (p : ℕ) := poles p (fun i => (quadraticMap c)^[i] a)
def orbitCut (c a : ℂ) (p : ℕ) :=
  cycleCut p (fun i => (quadraticMap c)^[i] a) (fun i => deriv ((quadraticMap c)^[i]) a)

end LeanLibrary.NeutralCycles
