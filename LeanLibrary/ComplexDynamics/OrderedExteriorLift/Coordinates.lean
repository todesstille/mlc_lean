module

public import LeanLibrary.ComplexDynamics.MarkedBlockSurgery.Result

/-! An ordered real lift of the map in exterior coordinates, along individual accesses. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrderedExteriorLift



open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t x y : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

/-- Height in turns, with the angular coordinate lifted to the line. -/
def half := {z : ℂ | 0 < z.re}
def read (L : ℂ × ℂ → ℂ) (z : ℂ) := L (wire z,0)
def lifted (L : ℂ × ℂ → ℂ) (z : ℂ) := z - read L z / (2*Real.pi:ℂ)

theorem read_cont (h : ChordLog E L) : ContinuousOn (read L) half := by
  apply h.cont.comp (f:=fun z => (wire z,0))
  · unfold wire;fun_prop
  · intro z hz
    exact ⟨(wire_mem hz).1,mem_ball_self one_pos,(wire_mem hz).2⟩

theorem read_eq (h : ChordLog E L) (hd : DirectDisk E) (hz : 0 < z.re) :
    Complex.exp (read L z) = E (wire z) / wire z := by
  have hh : (wire z,0) ∈ diskPairs :=
    ⟨(wire_mem hz).1,mem_ball_self one_pos,(wire_mem hz).2⟩
  simpa only [read,chordRatio,hd.center,sub_zero] using h.identity (wire z,0) hh

theorem lifted_cont (h : ChordLog E L) : ContinuousOn (lifted L) half :=
  continuousOn_id.sub ((read_cont h).div_const _)

theorem lifted_eq (h : ChordLog E L) (hd : DirectDisk E) (hz : 0 < z.re) :
    wire (lifted L z) = E (wire z) := by
  have he : (2*Real.pi:ℂ) ≠ 0 := by exact_mod_cast (show (2:ℝ)*Real.pi ≠ 0 by positivity)
  have hn : wire z ≠ 0 := (wire_mem hz).2
  rw [wire,lifted,show -(2*Real.pi:ℂ)*(z-read L z/(2*Real.pi)) =
    -(2*Real.pi:ℂ)*z+read L z by field_simp;ring,Complex.exp_add,read_eq h hd hz]
  exact mul_div_cancel₀ _ hn

theorem same_change (h : ChordLog E L) (hd : DirectDisk E)
    (hz : 0 < z.re) (hw : 0 < w.re) :
    read L z - read L w = read (L ∘ Prod.swap) z - read (L ∘ Prod.swap) w := by
  let f := fun t => read L t - read L w
  let g := fun t => read (L ∘ Prod.swap) t - read (L ∘ Prod.swap) w
  have hf : ContinuousOn f half := (read_cont h).sub continuousOn_const
  have hg : ContinuousOn g half := (read_cont h.swap).sub continuousOn_const
  have he (t : ℂ) (ht : t ∈ half) : Complex.exp (f t) = Complex.exp (g t) := by
    unfold f g
    rw [Complex.exp_sub,Complex.exp_sub,read_eq h hd ht,read_eq h hd hw,read_eq h.swap hd ht,
      read_eq h.swap hd hw]
  let : PreconnectedSpace half := isPreconnected_iff_preconnectedSpace.mp
    (convex_halfSpace_re_gt 0).isPreconnected
  have hh := Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuousOn_iff_continuous_domRestrict.mp hf) (continuousOn_iff_continuous_domRestrict.mp hg)
    (funext fun s => Subtype.ext (he s.val s.property)) (⟨w, hw⟩ : half)
    (show f w = g w by simp [f,g])
  exact congrFun hh (⟨z,hz⟩ : half)

end LeanLibrary.OrderedExteriorLift
