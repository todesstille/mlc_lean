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

theorem discarded_empty {t : ℝ} {A B : Set ℂ} (hb : IsClosed B)
    (hd : Disjoint A B) (hl : levelCurve t ⊆ A) (hn : (levelCurve t).Nonempty)
    (ho : IsOpen (greenBody t ∩ B)) : greenBody t ∩ B = ∅ := by
  -- BEGIN PROOF
  have hc : IsClosed (greenBody t ∩ B) :=
    (isClosed_le continuous_parameter_height continuous_const).inter hb
  obtain ⟨z, hz⟩ := hn
  refine (isClopen_iff.mp ⟨hc, ho⟩).resolve_right fun he => ?_
  have hz' : z ∈ greenBody t ∩ B := he.symm ▸ mem_univ z
  exact Set.disjoint_left.mp hd (hl hz) hz'.2
  -- END PROOF

end LeanLibrary.ParameterLevels
