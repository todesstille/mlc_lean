module

public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Initial
public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Image
public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Avoidance
public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Root
public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Sign
public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Step
public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Injective
public import LeanLibrary.ComplexDynamics.PostcriticalDisk.Derivative

public section
noncomputable section

namespace LeanLibrary.PostcriticalDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission

variable {c x : ℂ} {n : ℕ} {R : ℝ}

theorem disk_inverse (hr : 0 < R) (hf : freeDisk c ((quadraticMap c)^[n] x) R) :
    ∃ H, DiskInverse c x n R H := by
  induction n generalizing x with
  | zero => exact ⟨_,initial_inverse c x R⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hf
    obtain ⟨H,h⟩ := ih hf
    have hn := avoids_value hf (fun _ hz => inverse_range h hr hz)
    obtain ⟨G,ha,h0,he⟩ := inverse_root h.analytic h.value hn
    obtain ⟨F,hF,hx,hq⟩ := choose_inverse ha h0 he
    exact ⟨F,inverse_step h hF hx hq⟩

end LeanLibrary.PostcriticalDisk
