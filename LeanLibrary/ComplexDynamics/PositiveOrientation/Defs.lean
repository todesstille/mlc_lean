module

public import LeanLibrary.ComplexDynamics.QuadraticRigidity.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.PositiveOrientation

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
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.ExternalLimits
open LeanLibrary.QuadraticRigidity

def windingOne (H : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ A : ℂ → ℂ, ContinuousOn A (sphere 0 r) ∧
    ∀ w ∈ sphere (0 : ℂ) r, Complex.exp (A w) = (H w - H 0)/w

def rayPath (r : ℝ) (p : unitInterval × puncturedPlane) : ℂ :=
  (((1-p.1.val) * r / ‖p.2.val‖ + p.1.val : ℝ) : ℂ) * p.2.val

def secant (H : ℂ → ℂ) (w : ℂ) := (H w - H 0) / w
def circleBase (r : ℝ) (w : puncturedPlane) := rayPath r (0,w)
def radialQuotient (H : ℂ → ℂ) (r : ℝ) (p : unitInterval × puncturedPlane) :=
  secant H (rayPath r p)

end LeanLibrary.PositiveOrientation
