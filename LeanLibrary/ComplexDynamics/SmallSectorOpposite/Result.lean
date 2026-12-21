module

public import LeanLibrary.ComplexDynamics.SmallSectorOpposite.Trace
public import LeanLibrary.ComplexDynamics.SmallSectorOpposite.Mirror
public import LeanLibrary.ComplexDynamics.SmallSectorOpposite.Outside
public import LeanLibrary.ComplexDynamics.SmallSectorOpposite.Negative
public import LeanLibrary.ComplexDynamics.SmallSectorOpposite.NoTwo

public section
noncomputable section

namespace LeanLibrary.SmallSectorOpposite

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
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors

variable {g : ℂ → ℂ} {c x u v y w : ℂ} {d : ℝ}

theorem avoids_opposite (h : LandingPair c g x u v)
    (hd : angularWidth u v d) (hs : d < 1/2)
    (hy : y ∈ raySector g x u v) (hw : RayEnd c g w x) : -y ∈ offRay g w x := by
  by_contra hn
  have he := opposite_trace_value h hw (negative_trace hw (ray_trace hw hn))
  rw [small_opposite h hd hs] at he
  exact (not_lt_of_ge (width_scale hd).1.le) (he.symm.trans_lt hy.2)

theorem opposite_side (h : LandingPair c g x u v)
    (hd : angularWidth u v d) (hs : d < 1/2) (hy : y ∈ raySector g x u v) :
    -y ∈ offPair g u v x ∧ separation g u v x (-y) = 2*Real.pi*d := by
  have hn : -y ∈ offPair g u v x :=
    ⟨avoids_opposite h hd hs hy h.left,avoids_opposite h hd hs hy h.right⟩
  refine ⟨hn,(sector_options h hd hn).resolve_right (fun he => ?_)⟩
  have k := next_pair h
  have hb := pair_bound k ((double_domain h k y).mpr ⟨hy.1,hn⟩)
  rw [double_separation h k hy.1 hn] at hb
  exact two_large_impossible hs (negative_branch hd hy (sector_options h hd hy.1)) he hb

end LeanLibrary.SmallSectorOpposite
