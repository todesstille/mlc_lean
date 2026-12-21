module

public import LeanLibrary.ComplexDynamics.OrientedSectors.Width
public import LeanLibrary.ComplexDynamics.OrientedSectors.Double
public import LeanLibrary.ComplexDynamics.OrientedSectors.Mod
public import LeanLibrary.ComplexDynamics.OrientedSectors.Bounds
public import LeanLibrary.ComplexDynamics.OrientedSectors.Short
public import LeanLibrary.ComplexDynamics.OrientedSectors.Wide
public import LeanLibrary.ComplexDynamics.OrientedSectors.Open
public import LeanLibrary.ComplexDynamics.OrientedSectors.Swap

public section
noncomputable section

namespace LeanLibrary.OrientedSectors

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

variable {g : ℂ → ℂ} {c x u v y : ℂ} {d : ℝ}

theorem sector_options (h : LandingPair c g x u v)
    (hd : angularWidth u v d) (hy : y ∈ offPair g u v x) :
    separation g u v x y = 2*Real.pi*d ∨
    separation g u v x y = 2*Real.pi*d - 2*Real.pi := by
  obtain ⟨hl,hu⟩ := width_scale hd
  exact positive_options (pair_bound h hy) hl hu
    (width_congruence hd (separation_exp h.left h.right hy))

theorem small_opposite (h : LandingPair c g x u v)
    (hd : angularWidth u v d) (hs : d < 1/2) :
    separation g u v x (-x) = 2*Real.pi*d := by
  obtain ⟨ho,ha⟩ := opposite_reference h.left h.right h.nonzero
  exact small_sector_test hs ha (sector_options h hd ho)

theorem critical_sector (h : LandingPair c g x u v)
    (hd : angularWidth u v d) (hs : 1/2 < d) :
    (0:ℂ) ∈ raySector g x u v ∧ c ∈ raySector g (quadraticMap c x) (u^2) (v^2) := by
  obtain ⟨ho,ha⟩ := opposite_reference h.left h.right h.nonzero
  have he := large_sector_test hs ha (sector_options h hd ho)
  have hn : separation g u v x (-x) < 0 := by
    rw [he]
    exact sub_neg.mpr (width_scale hd).2
  obtain ⟨hz,hc,hm⟩ := critical_turn h
  exact ⟨⟨(zero_off h).1,hz.trans_lt hn⟩,hc,hm.trans_lt (mul_neg_of_pos_of_neg (by norm_num) hn)⟩

end LeanLibrary.OrientedSectors
