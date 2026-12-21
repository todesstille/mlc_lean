module

public import LeanLibrary.ComplexDynamics.InouShishikuraDomain.Result
public import Mathlib.Analysis.Complex.Convex

@[expose] public section
noncomputable section

namespace LeanLibrary.FatouStrip

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikuraDomain

def band (W : ℝ) : Set ℂ := {w | 0 < w.re ∧ w.re < W}

structure PetalData (f : ℂ → ℂ) (V : Set ℂ) where
  width : ℝ
  region : Set ℂ
  coord : ℂ → ℂ
  inv : ℂ → ℂ
  domain : region ⊆ V
  analytic : AnalyticOnNhd ℂ f V
  openRegion : IsOpen region
  excludes : (0 : ℂ) ∉ region
  fixed : f 0 = 0
  holomorphic : AnalyticOnNhd ℂ coord region
  maps : MapsTo coord region (band width)
  covers : MapsTo inv (band width) region
  left : LeftInvOn inv coord region
  right : RightInvOn inv coord (band width)
  abel : ∀ z ∈ region, f z ∈ region → coord (f z) = coord z + 1
  value : criticalValue ∈ region
  normalize : coord criticalValue = 1
  access : ∃ c ∈ closure region, c ∈ V ∧ f c = criticalValue

def Translates {f : ℂ → ℂ} {V : Set ℂ} (P : PetalData f V) : Prop :=
  ∀ w ∈ band (P.width-1), f (P.inv w) = P.inv (w+1)

end LeanLibrary.FatouStrip
