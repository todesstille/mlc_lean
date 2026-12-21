module

public import LeanLibrary.ComplexDynamics.IteratedProjection.Defs

public section

namespace LeanLibrary.IteratedProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain
open LeanLibrary.FatouStrip LeanLibrary.LogarithmicRotation
open LeanLibrary.PetalProjection
open LeanLibrary.ReturnStep
open LeanLibrary.TransitionGerm

theorem compose_germs {f : ℂ → ℂ} {V : Set ℂ} {P : PetalData f V} {R : ℂ → ℂ} {a : ℂ} {n t d : ℕ}
    (h : CommutesAt P (R^[n]) t a) (hc : ContinuousAt (f^[t]) a)
    (hu : CommutesAt P R d (f^[t] a)) : CommutesAt P (R^[n+1]) (t+d) a := by
  -- BEGIN PROOF
  unfold CommutesAt at h hu ⊢
  filter_upwards [h, hc.eventually hu] with z hz hstep
  rw [iterate_succ_apply', hz, Nat.add_comm t d, iterate_add_apply]
  exact hstep
  -- END PROOF

end LeanLibrary.IteratedProjection
