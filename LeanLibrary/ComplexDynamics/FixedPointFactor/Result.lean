module

public import LeanLibrary.ComplexDynamics.FixedPointFactor.Argument
public import LeanLibrary.ComplexDynamics.FixedPointFactor.Slope
public import LeanLibrary.ComplexDynamics.FixedPointFactor.Secant
public import LeanLibrary.ComplexDynamics.FixedPointFactor.Analytic
public import LeanLibrary.ComplexDynamics.FixedPointFactor.Norm
public import LeanLibrary.ComplexDynamics.FixedPointFactor.Identity
public import LeanLibrary.ComplexDynamics.FixedPointFactor.Base
public import LeanLibrary.ComplexDynamics.FixedPointFactor.Target
public import LeanLibrary.ComplexDynamics.FixedPointFactor.Position
public import LeanLibrary.ComplexDynamics.FixedPointFactor.AnalyticTwist

public section
noncomputable section

namespace LeanLibrary.FixedPointFactor

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation
open LeanLibrary.TwistedDomains LeanLibrary.CylinderProjection

variable {h : ℂ → ℂ} {l z : ℂ}

theorem cofactor_bounds (hh : h ∈ baseClass) (hl : l ∈ window) (hz : z ∈ localDisk) :
    3/16 ≤ ‖cofactor h l z‖ ∧ ‖cofactor h l z‖ ≤ 16 :=
  factor_norm hl (secant_slope (slope_control hh) (source_data hh hl).range (scaled_local hl hz))

theorem factor_data (hh : h ∈ baseClass) (hl : l ∈ window) : FactorData h l :=
  ⟨factor_analytic (slope_at_source (slope_control hh) (source_data hh hl).range)
    (fun _ hz => scaled_local hl hz),fun _ hz => (cofactor_bounds hh hl hz).2,
    factorization hh hl,origin_factor hh hl,target_factor hh hl⟩

theorem fixed_point_formulas (hh : h ∈ baseClass) (hl : l ∈ window) :
    sigma h l = (1-l) / cofactor h l 0 ∧
    deriv (twist h l) (sigma h l) = 1 + sigma h l * cofactor h l (sigma h l) := by
  have hf := factor_data hh hl
  have hz : (0 : ℂ) ∈ localDisk := by norm_num [localDisk,radius]
  exact ⟨position_formula hf (cofactor_bounds hh hl hz).1,hf.target.symm⟩

end LeanLibrary.FixedPointFactor
