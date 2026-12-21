module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Defs

public section

namespace LeanLibrary.LogarithmicRotation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint

theorem beta_jet {H : Family} (hk : kappa ≠ 0) (hm : mult H turn 0 = 1)
    (hd : HasDerivAt (mult H turn) (-kappa) 0) :
    betaFamily H 0 = 0 ∧ HasDerivAt (betaFamily H) (-1) 0 := by
  -- BEGIN PROOF
  have hslit : mult H turn 0 ∈ slitPlane := hm.symm ▸ one_mem_slitPlane
  constructor
  · change Complex.log (mult H turn 0) / kappa = 0
    rw [hm, log_one, zero_div]
  · change HasDerivAt (fun t => Complex.log (mult H turn t) / kappa) (-1) 0
    simpa only [hm, div_one, neg_div, div_self hk] using (hd.clog hslit).div_const kappa
  -- END PROOF

end LeanLibrary.LogarithmicRotation
