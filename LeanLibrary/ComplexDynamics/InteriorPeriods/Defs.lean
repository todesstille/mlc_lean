module

public import LeanLibrary.ComplexDynamics.RationalAttachments.Result
public import TauCeti.Analysis.Complex.Conformal.Montel.Basic

@[expose] public section
noncomputable section

namespace LeanLibrary.InteriorPeriods

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

/-- A subsequence of the critical orbit sampled at multiples of m. -/
def sample (m i : ℕ) (c : ℂ) : ℂ := (quadraticMap c)^[m*i] 0

def LimitOn (U : Set ℂ) (m : ℕ) (g : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ g U ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ c ∈ U, Tendsto (fun n => sample m (φ n) c) atTop (𝓝 (g c))

def ReturnsOn (p : ℕ) (g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ c ∈ U, (quadraticMap c)^[p] (g c) = g c

end LeanLibrary.InteriorPeriods
