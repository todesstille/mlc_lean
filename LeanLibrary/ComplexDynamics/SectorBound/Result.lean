module

public import LeanLibrary.ComplexDynamics.SectorBound.Probe
public import LeanLibrary.ComplexDynamics.SectorBound.Quotient
public import LeanLibrary.ComplexDynamics.SectorBound.Modulo
public import LeanLibrary.ComplexDynamics.SectorBound.Short
public import LeanLibrary.ComplexDynamics.SectorBound.Range
public import LeanLibrary.ComplexDynamics.SectorBound.Opposite

public section
noncomputable section

namespace LeanLibrary.SectorBound

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization
open LeanLibrary.SectorProbe

variable {g : ℂ → ℂ} {c x u v y z : ℂ}

theorem sector_bound (h : RayEnd c g u x) (k : RayEnd c g v x)
    (hc : c ∈ mandelbrotSet) (hx : AvoidsZero c x)
    (hy : y ∈ offPair g u v x) : |separation g u v x y| < 2 * Real.pi := by
  obtain ⟨w,hw,ho,he⟩ := external_representative h k hy
  rw [← he]
  exact probe_bound h k hc hx hw ho

theorem turn_modulo (h : RayEnd c g u x) (k : RayEnd c g v x)
    (hy : y ∈ offPair g u v x) (hz : z ∈ offPair g u v x) :
    ∃ n : ℤ, separation g u v x y = separation g u v x z + (n:ℝ)*(2*Real.pi) :=
  separation_congruence (separation_exp h k hy) (separation_exp h k hz)

theorem short_reference (h : RayEnd c g u x) (k : RayEnd c g v x)
    (hn : x ≠ 0) (hy : y ∈ offPair g u v x) (hb : |separation g u v x y| < Real.pi) :
    separation g u v x y = separation g u v x (-x) := by
  obtain ⟨ho,ha⟩ := opposite_reference h k hn
  exact short_unique hb ha (turn_modulo h k hy ho)

end LeanLibrary.SectorBound
