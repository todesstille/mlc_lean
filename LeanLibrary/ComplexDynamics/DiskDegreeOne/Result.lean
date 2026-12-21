module

public import LeanLibrary.ComplexDynamics.DiskDegreeOne.One
public import LeanLibrary.ComplexDynamics.DiskDegreeOne.Other
public import LeanLibrary.ComplexDynamics.DiskDegreeOne.Local
public import LeanLibrary.ComplexDynamics.DiskDegreeOne.Global
public import LeanLibrary.ComplexDynamics.DiskDegreeOne.Onto
public import LeanLibrary.ComplexDynamics.DiskDegreeOne.Injective
public import LeanLibrary.ComplexDynamics.DiskDegreeOne.Noncritical

public section
noncomputable section

namespace LeanLibrary.DiskDegreeOne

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

variable {U : Set ℂ} {f : ℂ → ℂ}

theorem one_over_regular (h : ProperToDisk U f)
    (h0 : (0 : ℂ) ∈ regularDisk U f) (hu : uniqueFiber U f 0) :
    ∀ y ∈ regularDisk U f, uniqueFiber U f y :=
  propagate_single (P := uniqueFiber U f) (regular_connected h)
    (fun _ hy => regular_local (single_near h hy) (other_near h hy.1)) h0 hu

theorem degree_one (h : ProperToDisk U f)
    (hm : (0 : ℂ) ∈ U) (hd : deriv f 0 = 1) (hz : ∀ z ∈ U, f z = 0 ↔ z = 0) :
    BijOn f U unitBall ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  have hr := regular_origin hd (fun z hmem => (hz z hmem).mp)
  have he : uniqueFiber U f 0 :=
    ⟨0,⟨hm,(hz 0 hm).mpr rfl⟩,fun z hmem => (hz z hmem.1).mp hmem.2⟩
  have hu := one_over_regular h hr he
  have hi := dense_injective h hu
  exact ⟨⟨h.maps,hi,dense_onto h hu⟩,fun _ hmem => disk_unramified h hi hmem⟩

theorem inverted_bijection :
    BijOn exteriorCoord exteriorDomain unitBall ∧ ∀ z ∈ exteriorDomain, deriv exteriorCoord z ≠ 0 :=
  degree_one proper_exterior (Or.inl rfl) infinity_normalized.deriv (fun _ h => exterior_zero h)

end LeanLibrary.DiskDegreeOne
