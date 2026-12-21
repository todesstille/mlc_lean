module

public import LeanLibrary.ComplexDynamics.FixedPairClopen.Defs

public section

namespace LeanLibrary.FixedPairClopen

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalEscape LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.CanonicalRays LeanLibrary.RayPersistence LeanLibrary.RayExceptions LeanLibrary.ConstantPortrait
open LeanLibrary.DividingFixedPoint LeanLibrary.RootRaySpecialization LeanLibrary.CardioidPortrait
open LeanLibrary.PrimaryRayPeriod LeanLibrary.FixedRayCycle LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ChildRayPortrait LeanLibrary.MarkedRayTransport LeanLibrary.ParabolicLanding
open LeanLibrary.FixedPointAccess LeanLibrary.AnalyticLanding LeanLibrary.PeriodicDirections
open LeanLibrary.FixedPairUniqueness

theorem outside_power {c x : ℂ} {n : ℕ} (hc : c ∈ beyondCardioid)
    (hx : quadraticMap c x = x) (hn : 0 < n) :
    1 < ‖deriv ((quadraticMap c)^[n]) x‖ := by
  -- BEGIN PROOF
  rw [fixed_power hx rfl n, norm_pow]
  exact one_lt_pow₀ (outside_fixed hc hx).1 hn.ne'
  -- END PROOF

end LeanLibrary.FixedPairClopen
