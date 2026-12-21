module

public import LeanLibrary.ComplexDynamics.ReflectedLift.Defs

public section

namespace LeanLibrary.ReflectedLift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm
open LeanLibrary.IteratedProjection LeanLibrary.FiniteCriticalLift
open LeanLibrary.PeriodicLift LeanLibrary.SectorReflection
open scoped ComplexConjugate

theorem iterate_multiplier {g : ℂ → ℂ} {n : ℕ} {a : ℂ} (ha : AnalyticAt ℂ (g^[n]) a)
    (he : (mirror g)^[n] = mirror (g^[n])) :
    deriv ((mirror g)^[n]) (conj a) = conj (deriv (g^[n]) a) := by
  -- BEGIN PROOF
  rw [he]
  exact (reflected_derivative ha.differentiableAt.hasDerivAt).deriv
  -- END PROOF

end LeanLibrary.ReflectedLift
