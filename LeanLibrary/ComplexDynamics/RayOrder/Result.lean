module

public import LeanLibrary.ComplexDynamics.RayOrder.Edge
public import LeanLibrary.ComplexDynamics.RayOrder.Phase
public import LeanLibrary.ComplexDynamics.RayOrder.Distinct
public import LeanLibrary.ComplexDynamics.RayOrder.Principal
public import LeanLibrary.ComplexDynamics.RayOrder.Reverse
public import LeanLibrary.ComplexDynamics.RayOrder.Crossing

public section
noncomputable section

namespace LeanLibrary.RayOrder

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
open LeanLibrary.SectorProbe
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors
open LeanLibrary.SmallSectorOpposite
open LeanLibrary.ExternalCoordinate
open LeanLibrary.SectorBiholomorphism

variable {g : ℂ → ℂ} {c x y u v : ℂ} {a b d e : ℝ}

theorem gap_from_width (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hd : angularWidth u v d) :
    angularGap u v = 2*Real.pi*d - Real.pi := by
  have hn := width_distinct hv hd
  have he := edge_ratio hu hv hn
  rw [hd.2.2] at he
  have hf := phase_gap he
  rw [Complex.sub_im] at hf
  exact short_unique (angle_gap hu hv hn) (width_principal hd) hf

theorem ordered_gap (ha : a < b) (hb : b < a+1) :
    angularGap (direction a) (direction b) = 2*Real.pi*(b-a)-Real.pi :=
  gap_from_width (direction_norm _) (direction_norm _) (direction_width ha hb)

theorem unlinked (hab : a < b) (hbd : b < d) (hde : d < e) (hea : e < a+1)
    (hu : RayEnd c g (direction a) x) (hv : RayEnd c g (direction d) x)
    (hr : RayEnd c g (direction b) y) (hs : RayEnd c g (direction e) y) :
    x = y := by
  by_contra hn
  exact impossible_rectangle (ordered_gap hab (by linarith))
    (ordered_gap (hab.trans (hbd.trans hde)) hea)
    ((gap_reverse _ _).trans (congrArg Neg.neg (ordered_gap hbd (by linarith))))
    (ordered_gap hde (by linarith)) (four_directions hu hv hr hs hn)

end LeanLibrary.RayOrder
