module

public import LeanLibrary.ComplexDynamics.SignedRayPortrait.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.PostcriticalDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission

def freeDisk (c y : ℂ) (R : ℝ) : Prop :=
  ∀ n : ℕ, (quadraticMap c)^[n] c ∉ ball y R

def postSeparated (c : ℂ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ y ∈ juliaBoundary c, freeDisk c y R

structure DiskInverse (c x : ℂ) (n : ℕ) (R : ℝ) (H : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ H unitBall
  value : H 0 = x
  identity : ∀ z ∈ unitBall, (quadraticMap c)^[n] (H z) = (quadraticMap c)^[n] x + R*z

end LeanLibrary.PostcriticalDisk
