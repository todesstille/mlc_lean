module

public import LeanLibrary.ComplexDynamics.OrderedExteriorLift.Radial

/-! OrderedExteriorLift — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrderedExteriorLift



open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t x y : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

theorem difference (h : ChordLog E L) (hd : DirectDisk E)
    (ha : End L a x) (hb : End L b y) (hu : direction a ≠ direction b)
    (hv : direction x ≠ direction y) :
    angularGap (direction x) (direction y) - angularGap (direction a) (direction b) =
      (a-x)*(2*Real.pi) - (b-y)*(2*Real.pi) := by
  have ha' := ha.radial h hd
  have hb' := hb.radial h hd
  refine tendsto_nhds_unique_of_eventuallyEq (ha'.gap hb' hu hv) (ha.read_limit.sub hb.read_limit) ?_
  filter_upwards [h.turn hd ha' hb' hu hv,time_eq,time_limit.eventually self_mem_nhdsWithin]
    with r hh hr ht
  have he := congrArg Complex.im (same_change h hd
    (show 0 < (loc (time r) a).re by rw [loc_re];exact ht)
    (show 0 < (loc (time r) b).re by rw [loc_re];exact ht))
  simp only [sub_im,read,comp_apply,hr,Prod.swap_prod_mk] at he ⊢
  unfold endTurn at hh
  linarith

/-- Two distinct limiting accesses are ordered on the chosen real lift.
The difference is fixed as a real turn, not just modulo the integers. -/
theorem ordered (h : ChordLog E L) (hd : DirectDisk E)
    (ha : End L a x) (hb : End L b y) (hab : a < b) (hba : b < a+1)
    (hv : direction x ≠ direction y) : x < y ∧ y < x+1 := by
  have he := difference h hd ha hb (width_distinct (direction_norm _) (direction_width hab hba)) hv
  rw [ordered_gap hab hba] at he
  have hg : |angularGap (direction x) (direction y)| < Real.pi :=
    angle_gap (direction_norm _) (direction_norm _) hv
  obtain ⟨hl,hu⟩ := abs_lt.mp hg
  exact ⟨lt_of_mul_lt_mul_left (a:=Real.pi) (by linarith) Real.pi_pos.le,
    lt_of_mul_lt_mul_left (a:=Real.pi) (by linarith) Real.pi_pos.le⟩

end LeanLibrary.OrderedExteriorLift
