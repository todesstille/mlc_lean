module

public import LeanLibrary.ComplexDynamics.PetalDisks.Result
public import LeanLibrary.ComplexDynamics.AbelDistortion.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.FatouRange

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate
open LeanLibrary.PetalEntry LeanLibrary.CriticalPetal LeanLibrary.CriticalOrbit LeanLibrary.TwistedDomains
open LeanLibrary.CriticalNeighborhood LeanLibrary.AbelContinuation
open LeanLibrary.CriticalFatou
open LeanLibrary.PetalDisks LeanLibrary.AbelDistortion

def viewed (h Φ : ℂ → ℂ) (z : ℂ) := Φ ∘ stepChart h z
def speed (h Φ : ℂ → ℂ) (z : ℂ) := deriv Φ z * stepVec h z

end LeanLibrary.FatouRange
