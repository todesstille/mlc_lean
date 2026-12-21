module

public import LeanLibrary.ComplexDynamics.MarkedRayTransport.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicCriticalOrbit

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots

structure UnitReturn (c a : ℂ) (m : ℕ) : Prop where
  positive : 0 < m
  fixed : (quadraticMap c)^[m] a = a
  derivative : deriv ((quadraticMap c)^[m]) a = 1

end LeanLibrary.ParabolicCriticalOrbit
