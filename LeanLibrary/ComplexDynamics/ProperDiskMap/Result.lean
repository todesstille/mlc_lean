module

public import LeanLibrary.ComplexDynamics.ProperDiskMap.Modulus
public import LeanLibrary.ComplexDynamics.ProperDiskMap.Component
public import LeanLibrary.ComplexDynamics.ProperDiskMap.Compact
public import LeanLibrary.ComplexDynamics.ProperDiskMap.Closed
public import LeanLibrary.ComplexDynamics.ProperDiskMap.Impossible
public import LeanLibrary.ComplexDynamics.ProperDiskMap.Open
public import LeanLibrary.ComplexDynamics.ProperDiskMap.Specialize

public section
noncomputable section

namespace LeanLibrary.ProperDiskMap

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

variable {U V : Set ℂ} {f : ℂ → ℂ} {z : ℂ}

theorem locally_nonconstant (h : ProperToDisk U f) (hz : z ∈ U) :
    ¬ (∀ᶠ w in 𝓝 z, f w = f z) := by
  intro he
  have hr := value_small h hz
  have hh := component_constant h hz he
  exact no_closed_component h hz hr hh (component_closed hz (constant_compact h hz hr hh))

theorem open_on_domain (h : ProperToDisk U f) (hv : V ⊆ U) (ho : IsOpen V) :
    IsOpen (f '' V) :=
  open_images h (fun _ hz => locally_nonconstant h hz) hv ho

theorem proper_exterior : ProperToDisk exteriorDomain exteriorCoord := by
  refine ⟨exterior_open,exterior_analytic,domain_maps,?_⟩
  intro r hr
  rw [inverted_low hr]
  exact compact_sublevel hr

end LeanLibrary.ProperDiskMap
