module

public import LeanLibrary.ComplexDynamics.MultipleReturnRoot.Evaluation
public import LeanLibrary.ComplexDynamics.MultipleReturnRoot.Degree
public import LeanLibrary.ComplexDynamics.MultipleReturnRoot.Derivative
public import LeanLibrary.ComplexDynamics.MultipleReturnRoot.Factor
public import LeanLibrary.ComplexDynamics.MultipleReturnRoot.Remaining
public import LeanLibrary.ComplexDynamics.MultipleReturnRoot.Other
public import LeanLibrary.ComplexDynamics.MultipleReturnRoot.Card
public import LeanLibrary.ComplexDynamics.MultipleReturnRoot.Positive

public section
noncomputable section

namespace LeanLibrary.MultipleReturnRoot

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions
open LeanLibrary.ConstantPortrait
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents
open LeanLibrary.FiniteExceptions
open LeanLibrary.CardioidPortrait
open LeanLibrary.PeriodicDirections

variable {p : ℕ} {a c : ℂ} {Z : Finset ℂ}

theorem residual_count (hp : 0 < p) (ha : IsPeriodicPt (quadraticMap c) p a)
    (hd : deriv ((quadraticMap c)^[p]) a = 1)
    (hs : ∀ z ∈ Z, z ≠ a ∧ IsPeriodicPt (quadraticMap c) p z) :
    2 + Z.card ≤ 2^p := by
  have he := return_degree c hp
  have hn := nonzero_return he
  have hx : (fixedPolynomial c p).eval a = 0 :=
    (return_eval c p a).trans (sub_eq_zero.mpr ha)
  obtain ⟨B,hB⟩ := multiple_factor hn hx (return_derivative_eval (return_eval c p) hd)
  obtain ⟨hb,hdg⟩ := factor_degree hn hB
  have hz : Z.card ≤ B.natDegree := by
    apply finite_root_bound hb
    intro z h
    exact other_roots hB (hs z h).1 ((return_eval c p z).trans (sub_eq_zero.mpr (hs z h).2))
  rw [← he,hdg]
  exact Nat.add_le_add_left hz 2

end LeanLibrary.MultipleReturnRoot
