module

public import LeanLibrary.ComplexDynamics.ParameterLevels.Radius
public import LeanLibrary.ComplexDynamics.ParameterLevels.Forward
public import LeanLibrary.ComplexDynamics.ParameterLevels.Backward
public import LeanLibrary.ComplexDynamics.ParameterLevels.Circle
public import LeanLibrary.ComplexDynamics.ParameterLevels.Discard
public import LeanLibrary.ComplexDynamics.ParameterLevels.Clopen
public import LeanLibrary.ComplexDynamics.ParameterLevels.Side
public import LeanLibrary.ComplexDynamics.ParameterLevels.Subset

public section
noncomputable section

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

variable {t : ℝ}

theorem connected_level (ht : 0 < t) : IsConnected (levelCurve t) := by
  have hs := circle_inside ht
  rw [← Subset.antisymm (level_forward hs) (level_backward ht)]
  exact circle_connected (Real.exp_pos _).le hs

theorem connected_body (ht : 0 < t) : IsConnected (greenBody t) := by
  have hc := connected_level ht
  have hz : (0 : ℂ) ∈ greenBody t :=
    ((height_membership 0).mpr zero_mem_mandelbrotSet).le.trans ht.le
  have he : IsClosed (greenBody t) := isClosed_le continuous_parameter_height continuous_const
  refine ⟨⟨0,hz⟩,(isPreconnected_iff_subset_of_fully_disjoint_closed he).mpr ?_⟩
  intro A B ha hb hi hd
  rcases level_side hc ha hb hi hd with hl | hl
  · exact Or.inl (one_side hi (discarded_empty hb hd hl hc.nonempty (discarded_open ha hi hd hl)))
  · have hi' : greenBody t ⊆ B ∪ A := by rwa [union_comm]
    exact Or.inr (one_side hi' (discarded_empty ha hd.symm hl hc.nonempty
      (discarded_open hb hi' hd.symm hl)))

end LeanLibrary.ParameterLevels
