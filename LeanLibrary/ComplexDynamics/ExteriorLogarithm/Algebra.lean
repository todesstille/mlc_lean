module

public import LeanLibrary.ComplexDynamics.ExteriorLogarithm.Defs

public section

namespace LeanLibrary.ExteriorLogarithm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion

theorem log_ratio {A B D u v z w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (ha : Complex.exp A = v/u) (hb : Complex.exp B = v*w) (hd : Complex.exp D = u*z) :
    Complex.exp (B-A-D) = w/z := by
  -- BEGIN PROOF
  rw [Complex.exp_sub, Complex.exp_sub, ha, hb, hd]
  field_simp [hu, hv, hz]
  -- END PROOF

end LeanLibrary.ExteriorLogarithm
