module

public import LeanLibrary.ComplexDynamics.DiskTrace.Boundary
public import TauCeti.Analysis.Complex.Euclidean.Plane
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

/-! DiskTrace — Plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DiskTrace

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology
variable {Ω : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {x : ℂ} {r : ℝ}

abbrev Plane := WithLp 2 (ℝ × ℝ)

def disk (x : ℂ) (r : ℝ) : Opens ℂ := ⟨ball x r,isOpen_ball⟩

def axes : ℂ ≃ᵃⁱ[ℝ] Plane := Complex.equivRealProdL2.toAffineIsometryEquiv

def patch (x : ℂ) (r : ℝ) : Opens Plane := ⟨ball (axes x) r,isOpen_ball⟩

theorem lipschitz (x : ℂ) (hr : 0 < r) :
    (patch x r : Set Plane).IsLipschitzDomainWith 1 :=
  isLipschitzDomainWith_ball _ hr one_pos

theorem bounded (x : ℂ) (r : ℝ) :
    IsBounded (patch x r : Set Plane) := isBounded_ball

theorem pullback (x : ℂ) (r : ℝ) :
    (patch x r : Set Plane) = axes.symm ⁻¹' (disk x r : Set ℂ) := by
  ext y
  change dist y (axes x) < r ↔ dist (axes.symm y) x < r
  rw [← axes.isometry.dist_eq (axes.symm y) x,axes.apply_symm_apply]

end LeanLibrary.DiskTrace
