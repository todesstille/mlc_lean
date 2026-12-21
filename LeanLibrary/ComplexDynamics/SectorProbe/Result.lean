module

public import LeanLibrary.ComplexDynamics.SectorProbe.Polar
public import LeanLibrary.ComplexDynamics.SectorProbe.Exterior
public import LeanLibrary.ComplexDynamics.SectorProbe.Variation
public import LeanLibrary.ComplexDynamics.SectorProbe.Avoid
public import LeanLibrary.ComplexDynamics.SectorProbe.Arc
public import LeanLibrary.ComplexDynamics.SectorProbe.ArcDomain

public section
noncomputable section

namespace LeanLibrary.SectorProbe

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization

variable {g : ℂ → ℂ} {c u v w x y z : ℂ} {t : ℝ}

theorem separation_on_ray (h : RayEnd c g u x) (k : RayEnd c g v x)
    (l : RayEnd c g w y) (hn : x ≠ y) (ht : 0 < t) :
    separation g u v x (dynRay g w t) = separation g u v x y := by
  have hs := ray_union_off h k l hn (fun _ hd =>
    ⟨ray_avoids h l.unit (different_directions h l hn) hd,
      ray_avoids k l.unit (different_directions k l hn) hd⟩)
  exact constant_on_sector h k (ray_union_connected l) hs
    (Or.inr ⟨t,ht,rfl⟩) (Or.inl rfl)

theorem exterior_probe (h : RayEnd c g u x) (k : RayEnd c g v x)
    (hc : c ∈ mandelbrotSet) (hx : AvoidsZero c x)
    (hz : z ∈ outside c) (ho : z ∈ offPair g u v x) :
    ∃ q : ℚ, ∃ y, x ≠ y ∧ RayEnd c g (direction q) y ∧
      separation g u v x z = separation g u v x y := by
  obtain ⟨a,t,ht,he⟩ := exterior_angle h.chart hz (fun _ hw => polar_direction hw)
  have he' : Tendsto (fun b : ℝ => dynRay g (direction b) t) (𝓝 a) (𝓝 z) := by
    rw [← he]
    exact (angle_continuity h.chart ht).continuousAt
  have hp := he'.eventually (local_separation h k ho)
  obtain ⟨q,hq,y,hy,l⟩ := other_landing_near h.chart hc hx hp
  exact ⟨q,y,hy,l,hq.2.symm.trans (separation_on_ray h k l hy ht)⟩

end LeanLibrary.SectorProbe
