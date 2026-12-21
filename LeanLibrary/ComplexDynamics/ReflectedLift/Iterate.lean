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

theorem mirror_iterate (f : ℂ → ℂ) (n : ℕ) : (mirror f)^[n] = mirror (f^[n]) := by
  -- BEGIN PROOF
  induction n with
  | zero =>
    funext z
    simp only [iterate_zero_apply, iterate_zero, mirror, id_eq, Complex.conj_conj]
  | succ n ih =>
    funext z
    rw [iterate_succ_apply', ih]
    simp only [mirror, Complex.conj_conj, iterate_succ_apply']
  -- END PROOF

end LeanLibrary.ReflectedLift
