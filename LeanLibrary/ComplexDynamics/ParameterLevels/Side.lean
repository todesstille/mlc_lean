module

public import LeanLibrary.ComplexDynamics.ParameterLevels.Defs

public section

namespace LeanLibrary.ParameterLevels

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity
open LeanLibrary.CriticalProduct
open LeanLibrary.ParameterRoots
open LeanLibrary.ParameterAnalyticity
open LeanLibrary.ParameterInfinity
open LeanLibrary.ExteriorProperness
open LeanLibrary.ProperDiskMap
open LeanLibrary.BranchImages
open LeanLibrary.RegularDisk
open LeanLibrary.ProperFibers
open LeanLibrary.ConstantPortrait
open LeanLibrary.DiskDegreeOne
open LeanLibrary.ExternalCoordinate
open LeanLibrary.MandelbrotUniformization

theorem level_side {t : ℝ} {A B : Set ℂ} (hc : IsConnected (levelCurve t))
    (ha : IsClosed A) (hb : IsClosed B) (hi : greenBody t ⊆ A ∪ B) (hd : Disjoint A B) :
    levelCurve t ⊆ A ∨ levelCurve t ⊆ B := by
  -- BEGIN PROOF
  have hclosed : IsClosed (levelCurve t) := isClosed_eq continuous_parameter_height continuous_const
  have hsub : levelCurve t ⊆ greenBody t := fun z hz => (show parameterHeight z = t from hz).le
  exact (isPreconnected_iff_subset_of_fully_disjoint_closed hclosed).mp
    hc.isPreconnected A B ha hb (hsub.trans hi) hd
  -- END PROOF

end LeanLibrary.ParameterLevels
