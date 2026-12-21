module

public import LeanLibrary.ComplexDynamics.SatelliteRootData.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteSector

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ParabolicRoots LeanLibrary.ClosedComponents LeanLibrary.RationalAttachments
open LeanLibrary.HyperbolicComponents LeanLibrary.HyperbolicBoundary LeanLibrary.MultiplierRegularity
open LeanLibrary.SatelliteAttachment LeanLibrary.MilnorUniformization LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteRootData
open LeanLibrary.CharacteristicPair LeanLibrary.NeutralChords LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods LeanLibrary.ChildInWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.SatelliteWakeMark LeanLibrary.DynamicalRays

structure SectorData (n m : ℕ) (J : Set ℂ) (θ : ℚ) (r x : ℂ) (a b : ℝ) (f : ℂ → ℂ) : Prop where
  root : IsRoot (m+1) J r
  short : n < m+1
  narrow : b-a < 1/2
  rays : parameterAccess r = {direction a,direction b}
  wake : WakeData a b m r
  child : J ⊆ openWake a b r
  boundary : closure J \ {r} ⊆ openWake a b r
  branch : WakeBranch a b r x n f
  angle : deriv ((quadraticMap r)^[n]) (f r) = rotation θ
  portrait : ∀ d ∈ closedWake a b r, CharacteristicGap d (seriesAt d) (f d) a b m

end LeanLibrary.SatelliteSector
