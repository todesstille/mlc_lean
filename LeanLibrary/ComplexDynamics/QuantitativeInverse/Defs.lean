module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Result
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Connected.Basic

@[expose] public section
noncomputable section

namespace LeanLibrary.QuantitativeInverse

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily

def radius : ℝ := 1/1000000

def Secants (v : ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ x ∈ closedBall (0 : ℂ) r, ∀ y ∈ closedBall (0 : ℂ) r,
    3/4 * ‖y-x‖ ≤ ‖v y - v x‖ ∧ ‖v y - v x‖ ≤ 4 * ‖y-x‖

structure Controlled (v : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ v (closedBall 0 r)
  lower : 1 ≤ ‖deriv v 0‖
  upper : ‖deriv v 0‖ ≤ 7/2
  variation : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv v z - deriv v 0‖ ≤ 1/4

def localInv (v : ℂ → ℂ) (r : ℝ) := Function.invFunOn v (ball (0 : ℂ) r)

structure InverseDisk (v g : ℂ → ℂ) (r : ℝ) : Prop where
  secants : Secants v r
  injective : InjOn v (closedBall 0 r)
  regular : ∀ z ∈ closedBall (0 : ℂ) r, deriv v z ≠ 0
  left : LeftInvOn g v (ball 0 r)
  right : RightInvOn g v (ball (v 0) (r/2))
  maps : MapsTo g (ball (v 0) (r/2)) (ball 0 r)
  analytic : AnalyticOnNhd ℂ g (ball (v 0) (r/2))

end LeanLibrary.QuantitativeInverse
