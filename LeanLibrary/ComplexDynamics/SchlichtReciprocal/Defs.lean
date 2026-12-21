module

public import LeanLibrary.ComplexDynamics.InouShishikura.SecondDerivative
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section
noncomputable section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

def ratio (f : ℂ → ℂ) (z : ℂ) := (dslope f 0 z)⁻¹

def centered (w : ℂ) := (w - 1) / (81/16 - w)

def normalized (φ : ℂ → ℂ) (z : ℂ) := (-1/2 : ℂ) * φ (diskParam z)

end LeanLibrary.SchlichtReciprocal
