module

public import LeanLibrary.ComplexDynamics.CriticalFatou.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalDisks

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

def stepVec (h : ℂ → ℂ) (z : ℂ) := h z - z
def stepChart (h : ℂ → ℂ) (z u : ℂ) := z + stepVec h z * u
def deepEnough (R : ℝ) (n : ℕ) : Prop := 2000000 + 64 * R ≤ (n : ℝ)

end LeanLibrary.PetalDisks
