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

theorem discarded_open {t : ℝ} {A B : Set ℂ} (ha : IsClosed A) (hi : greenBody t ⊆ A ∪ B)
    (hd : Disjoint A B) (hl : levelCurve t ⊆ A) : IsOpen (greenBody t ∩ B) := by
  -- BEGIN PROOF
  have he : greenBody t ∩ B = {c : ℂ | parameterHeight c < t} ∩ Aᶜ := by
    ext c
    constructor
    · rintro ⟨hc, hb⟩
      have hn : c ∉ A := fun hca => Set.disjoint_left.mp hd hca hb
      have hle : parameterHeight c ≤ t := hc
      exact ⟨lt_of_le_of_ne hle (fun h => hn (hl h)), hn⟩
    · rintro ⟨hc, hn⟩
      have hlt : parameterHeight c < t := hc
      have hbody : c ∈ greenBody t := hlt.le
      exact ⟨hbody, (hi hbody).resolve_left hn⟩
  rw [he]
  exact (isOpen_lt continuous_parameter_height continuous_const).inter ha.isOpen_compl
  -- END PROOF

end LeanLibrary.ParameterLevels
