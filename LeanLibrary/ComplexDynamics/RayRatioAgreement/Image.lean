module

public import LeanLibrary.ComplexDynamics.RayRatioAgreement.Defs

public section

namespace LeanLibrary.RayRatioAgreement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait
open LeanLibrary.ExteriorRatioLog
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.ParameterHeight
open LeanLibrary.LocalSlit LeanLibrary.SlitConnectivity LeanLibrary.GreenContinuity LeanLibrary.VanishingArgument

theorem tail_trace {u r : ℂ} {T : ℝ} (ht : 0 < T) :
    MapsTo (parameterRay u) (Ici T) (closedTrace u r) := by
  -- BEGIN PROOF
  intro t htT
  exact Or.inr (mem_image_of_mem (parameterRay u) (ht.trans_le htT))
  -- END PROOF

end LeanLibrary.RayRatioAgreement
