module

public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicInfinity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

def coeff (h : ℂ → ℂ) := deriv (slopeMap h) 0
def invertAt (A z : ℂ) := -(A*z)⁻¹
def transit (h : ℂ → ℂ) (z : ℂ) := invertAt (coeff h) z
def infinityMap (h : ℂ → ℂ) (w : ℂ) := transit h (h (transit h w))
def outerRadius : ℝ := 2000000
def errInf : ℝ := 500000

end LeanLibrary.ParabolicInfinity
