module

public import LeanLibrary.ComplexDynamics.DiskRadical.Disk
public import LeanLibrary.ComplexDynamics.DiskRadical.Continuous
public import LeanLibrary.ComplexDynamics.DiskRadical.Square
public import LeanLibrary.ComplexDynamics.DiskRadical.Neighborhood
public import LeanLibrary.ComplexDynamics.DiskRadical.Derivative
public import LeanLibrary.ComplexDynamics.DiskRadical.Branch
public import LeanLibrary.ComplexDynamics.DiskRadical.Sign
public import LeanLibrary.ComplexDynamics.DiskRadical.Power
public import LeanLibrary.ComplexDynamics.DiskRadical.Punctured
public import LeanLibrary.ComplexDynamics.DiskRadical.Initial

public section
noncomputable section

namespace LeanLibrary.DiskRadical

open Complex Function Filter Metric Set Topology
open scoped Topology

variable {g F : ℂ → ℂ}

theorem root_analytic (ha : AnalyticOnNhd ℂ g unitBall)
    (hn : ∀ z ∈ unitBall, g z ≠ 0) (hc : ContinuousOn F unitBall)
    (he : ∀ z ∈ unitBall, F z ^ 2 = g z) : AnalyticOnNhd ℂ F unitBall := by
  apply (Complex.analyticOnNhd_iff_differentiableOn (show IsOpen unitBall from isOpen_ball)).mpr
  intro z hz
  obtain ⟨ht,hz',hw⟩ := root_near hz (hn z hz) hc he
  refine (root_differentiable (ha z hz) ht hz' ?_).differentiableWithinAt
  filter_upwards [hw] with w h
  exact slope_square_root (he z hz) (he w h.1) h.2

theorem normalized_radical (ha : AnalyticOnNhd ℂ g unitBall)
    (hn : ∀ z ∈ unitBall, g z ≠ 0) (h0 : realStart (g 0)) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G unitBall ∧ realStart (G 0) ∧
      ∀ z ∈ unitBall, G z ^ 2 = g z := by
  obtain ⟨f,hc,he⟩ := root_continuous ha hn disk_simply_connected
  exact normalize_root h0 (root_analytic ha hn hc he) he (fun _ hw => choose_sign hw)

end LeanLibrary.DiskRadical
