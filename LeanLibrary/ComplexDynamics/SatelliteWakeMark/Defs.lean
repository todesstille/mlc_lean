module

public import LeanLibrary.ComplexDynamics.BoundaryBranch.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteWakeMark

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.SlitConnectivity LeanLibrary.AnalyticLanding LeanLibrary.SlitBranchIdentity
open LeanLibrary.BoundaryBranch
open LeanLibrary.ParabolicRoots LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.ExactApproach LeanLibrary.LocalWake LeanLibrary.FreePeriodicReturn LeanLibrary.RepellingPath
open LeanLibrary.CharacteristicGap LeanLibrary.CanonicalRays LeanLibrary.QuadraticContact
open LeanLibrary.ClosedParameters

structure WakeBranch (a b : ℝ) (r x : ℂ) (p : ℕ) (f : ℂ → ℂ) : Prop where
  center : f r = x
  label : EqOn f (wakeMark a) (openWake a b r)
  analytic : AnalyticOnNhd ℂ f (insert r (openWake a b r))
  exactPeriod : ∀ d ∈ insert r (openWake a b r), minimalPeriod (quadraticMap d) (f d) = p
  simple : ∀ d ∈ insert r (openWake a b r), deriv ((quadraticMap d)^[p]) (f d) ≠ 1
  repelling : ∀ d ∈ openWake a b r, 1 < ‖deriv ((quadraticMap d)^[p]) (f d)‖
  multiplier : AnalyticOnNhd ℂ (fun d => deriv ((quadraticMap d)^[p]) (f d))
    (insert r (openWake a b r))

end LeanLibrary.SatelliteWakeMark
