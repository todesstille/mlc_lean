module

public import LeanLibrary.ComplexDynamics.UniformTimeJet.Defs

public section

namespace LeanLibrary.UniformTimeJet

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch
open LeanLibrary.PrimitivePath
open LeanLibrary.SatellitePath
open LeanLibrary.ClosedComponents
open LeanLibrary.RepellingPath
open LeanLibrary.ReturnSecants

theorem time_model (q : ℕ) :
    HasDerivAt (fun t : ℂ => powerJump q ((1+t)^q)) ((q:ℂ)^2) 0 := by
  -- BEGIN PROOF
  have hp : HasDerivAt (fun t : ℂ => (1 + t) ^ q) (q : ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_add 1).fun_pow q
  have hj : HasDerivAt (powerJump q) (q : ℂ) ((1 + (0 : ℂ)) ^ q) := by
    simpa only [add_zero, one_pow] using (power_jump_germ q).2.2
  simpa only [Function.comp_def, pow_two] using! hj.comp 0 hp
  -- END PROOF

end LeanLibrary.UniformTimeJet
