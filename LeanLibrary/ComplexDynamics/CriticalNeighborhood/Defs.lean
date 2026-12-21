module

public import LeanLibrary.ComplexDynamics.TwistedDomains.Result
public import LeanLibrary.ComplexDynamics.CriticalOrbit.Result
public import LeanLibrary.ComplexDynamics.PetalEntry.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalNeighborhood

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

def high : Set ℂ := {z | 27/2 < height z}
def funnel (h : ℂ → ℂ) : Set ℂ := ball 0 (3/20) ∩ h ⁻¹' high

end LeanLibrary.CriticalNeighborhood
