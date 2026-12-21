module

public import LeanLibrary.ComplexDynamics.ThinArcLimit.Reverse
public import LeanLibrary.ComplexDynamics.ThinArcLimit.Close
public import LeanLibrary.ComplexDynamics.ThinArcLimit.Perturb
public import LeanLibrary.ComplexDynamics.ThinArcLimit.Witness
public import LeanLibrary.ComplexDynamics.ThinArcLimit.AtIndex
public import LeanLibrary.ComplexDynamics.ThinArcLimit.ArcImage
public import LeanLibrary.ComplexDynamics.ThinArcLimit.Contradiction

public section
noncomputable section

namespace LeanLibrary.ThinArcLimit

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
open LeanLibrary.InverseArc

variable {c x y : ℂ} {ε R : ℝ} {S : ℕ → Set ℂ} {b d : ℕ → ℂ} {U : Set ℂ}

theorem orbit_enters (h : ThinArcs c x y ε S b d) (hr : 0 < R) (he : 8*ε < R)
    (hf : ∀ z ∈ juliaBoundary c \ U, freeDisk c z R) :
    ∀ᶠ k : ℕ in atTop, (quadraticMap c)^[k] x ∈ U := by
  obtain ⟨w,hw,ha⟩ := escape_probe (R := R) h.start h.positive
  filter_upwards [ha] with k hk
  by_contra hn
  have hd := hf _ ⟨boundary_iterate (boundary_julia c) k h.start,hn⟩
  apply probe_impossible h hw
  filter_upwards [probe_at_index h.left_limit hr hk,eventual_thin h he k] with i hi ht
  exact connected_omission (half_pos hr) (near_free_disk hd hi.1) (h.connected i)
    (h.left i) (h.right i) ht hi.2

end LeanLibrary.ThinArcLimit
