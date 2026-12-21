module

public import LeanLibrary.ComplexDynamics.ConstantPortrait.Together
public import LeanLibrary.ComplexDynamics.ConstantPortrait.Apart
public import LeanLibrary.ComplexDynamics.ConstantPortrait.Local
public import LeanLibrary.ComplexDynamics.ConstantPortrait.Subtype
public import LeanLibrary.ComplexDynamics.ConstantPortrait.Clopen
public import LeanLibrary.ComplexDynamics.ConstantPortrait.Connected
public import LeanLibrary.ComplexDynamics.ConstantPortrait.Diagonal
public import LeanLibrary.ComplexDynamics.ConstantPortrait.Transitive

public section
noncomputable section

namespace LeanLibrary.ConstantPortrait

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

variable {S : Set ℂ} {p : ℕ} {u v c d : ℂ}

theorem portrait_invariant (hs : IsPreconnected S) (hr : S ⊆ rayRegular p)
    (hp : 0 < p) (hc : c ∈ S) (hd : d ∈ S) : portraitEq p c d := by
  intro a b ha hb
  have hm : S ⊆ mandelbrotSet := fun _ hz => (hr hz).1
  have hl : ∀ z ∈ S, ∀ᶠ w in 𝓝[S] z, together z a b ↔ together w a b := by
    intro z hz
    exact predicate_local (P := fun y => together y a b) hm
      (together_near (hr hz) hp ha hb) (apart_near (hr hz) hp ha hb)
  exact constant_on_subtype (P := fun y => together y a b) hs
    (clopen_on_subtype (S := S) (P := fun y => together y a b) (local_on_subtype (S := S) (P := fun y => together y a b) hl)) hc hd

theorem interior_portrait (hs : IsPreconnected S) (hi : S ⊆ interior mandelbrotSet)
    (hp : 0 < p) (hc : c ∈ S) (hd : d ∈ S) : portraitEq p c d :=
  portrait_invariant hs (hi.trans (regular_interior p)) hp hc hd

end LeanLibrary.ConstantPortrait
