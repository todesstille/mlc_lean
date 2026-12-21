module

public import LeanLibrary.ComplexDynamics.CriticalProduct.Identity
public import LeanLibrary.ComplexDynamics.CriticalProduct.Projections
public import LeanLibrary.ComplexDynamics.CriticalProduct.Radius
public import LeanLibrary.ComplexDynamics.CriticalProduct.Estimate
public import LeanLibrary.ComplexDynamics.CriticalProduct.Powers
public import LeanLibrary.ComplexDynamics.CriticalProduct.Limit
public import LeanLibrary.ComplexDynamics.CriticalProduct.Compose
public import LeanLibrary.ComplexDynamics.CriticalProduct.Polynomial

public section
noncomputable section

namespace LeanLibrary.CriticalProduct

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

theorem product_limit {c : ℂ} (hc : c ∈ escapingParameters) :
    Tendsto (fun p : ℕ × ℂ => orbitProduct p.1 p.2) (around c) (𝓝 1) := by
  obtain ⟨hf,hs⟩ := around_projections c
  obtain ⟨r,hp,hr,he⟩ := local_factor hc
  have hh := hs.eventually he
  have hi := coord_decay (iter_decay hp hr) hf (hh.mono (fun p h => iter_bound h.1 h.2 p.1))
  apply (value_limit hs hi).congr'
  filter_upwards [hh] with p h
  exact (product_formula h.1 p.1).symm

end LeanLibrary.CriticalProduct
