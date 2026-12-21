module

public import LeanLibrary.ComplexDynamics.InverseArc.OpenImage
public import LeanLibrary.ComplexDynamics.InverseArc.ClosedImage
public import LeanLibrary.ComplexDynamics.InverseArc.Half
public import LeanLibrary.ComplexDynamics.InverseArc.Connected
public import LeanLibrary.ComplexDynamics.InverseArc.Window
public import LeanLibrary.ComplexDynamics.InverseArc.SmallOmit
public import LeanLibrary.ComplexDynamics.InverseArc.Bound

public section
noncomputable section

namespace LeanLibrary.InverseArc

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure
open LeanLibrary.ParabolicDrift
open LeanLibrary.ParabolicIsolation
open LeanLibrary.IsolatedParabolicCycle
open LeanLibrary.DiskRadical LeanLibrary.DiskOmission

variable {H : ℂ → ℂ} {c x y w : ℂ} {S : Set ℂ} {R : ℝ} {n : ℕ}

theorem connected_lift (h : DiskInverse c x n R H) (hr : 0 < R) (hs : IsPreconnected S)
    (hx : x ∈ S) (ht : thinImage c x n R S) :
    S ⊆ H '' closedBall (0 : ℂ) (1/2) := by
  obtain ⟨hn,hi⟩ := branch_window h hx ht (fun _ hz => branch_half h hr hz)
  exact branch_propagates hs (branch_open h.analytic (inverse_inj h hr)) (branch_closed h.analytic)
    (image_mono (closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1))) hn hi

theorem connected_omission (hr : 0 < R) (hf : freeDisk c ((quadraticMap c)^[n] x) R)
    (hs : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S) (ht : thinImage c x n R S)
    (hw : R ≤ dist ((quadraticMap c)^[n] w) ((quadraticMap c)^[n] x)) :
    dist y x ≤ 8 * dist w x := by
  obtain ⟨H,h⟩ := disk_inverse hr hf
  have hn : w ∉ H '' unitBall := by
    rintro ⟨z,hz,rfl⟩
    exact (not_lt.mpr hw) (mem_ball.mp (inverse_range h hr hz))
  exact branch_comparison h.analytic (inverse_inj h hr) h.value
    (connected_lift h hr hs hx ht hy) hn (fun _ hz => half_omit hz)

end LeanLibrary.InverseArc
