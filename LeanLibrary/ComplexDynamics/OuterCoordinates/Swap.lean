module

public import LeanLibrary.ComplexDynamics.OuterCoordinates.Defs

public section

namespace LeanLibrary.OuterCoordinates

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap

theorem inverses_bijective {g j : ℂ → ℂ} {U V : Set ℂ}
    (ha : ∀ z ∈ U, g z ∈ V ∧ j (g z) = z)
    (hb : ∀ w ∈ V, j w ∈ U ∧ g (j w) = w) :
    BijOn g U V ∧ BijOn j V U := by
  -- BEGIN PROOF
  refine ⟨⟨fun z hz => (ha z hz).1, ?_, ?_⟩, ⟨fun w hw => (hb w hw).1, ?_, ?_⟩⟩
  · intro z hz z' hz' he
    exact (ha z hz).2.symm.trans ((congrArg j he).trans (ha z' hz').2)
  · intro w hw
    exact ⟨j w, (hb w hw).1, (hb w hw).2⟩
  · intro w hw w' hw' he
    exact (hb w hw).2.symm.trans ((congrArg g he).trans (hb w' hw').2)
  · intro z hz
    exact ⟨g z, (ha z hz).1, (ha z hz).2⟩
  -- END PROOF

end LeanLibrary.OuterCoordinates
