module

public import LeanLibrary.ComplexDynamics.RoomSeparation.Defs

public section

namespace LeanLibrary.RoomSeparation

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion

theorem turn_sides {g : ℂ → ℂ} {c x u v a b : ℂ} {d : ℝ} (h : Cut c g x u v) (hd : angularWidth u v d)
    (ha : a ∈ offPair g u v x) (hb : b ∈ offPair g u v x)
    (hn : separation g u v x a ≠ separation g u v x b) :
    (a ∈ raySector g x v u ∧ b ∈ raySector g x u v) ∨
    (a ∈ raySector g x u v ∧ b ∈ raySector g x v u) := by
  -- BEGIN PROOF
  have ⟨hl, hr⟩ := width_scale hd
  rw [reverse_sector]
  rcases sector_options h.pair hd ha with hap | ham
  · rcases sector_options h.pair hd hb with hbp | hbm
    · exact (hn (hap.trans hbp.symm)).elim
    · exact Or.inl ⟨⟨ha, hap ▸ hl⟩, ⟨hb, hbm ▸ sub_neg.mpr hr⟩⟩
  · rcases sector_options h.pair hd hb with hbp | hbm
    · exact Or.inr ⟨⟨ha, ham ▸ sub_neg.mpr hr⟩, ⟨hb, hbp ▸ hl⟩⟩
    · exact (hn (ham.trans hbm.symm)).elim
  -- END PROOF

end LeanLibrary.RoomSeparation
