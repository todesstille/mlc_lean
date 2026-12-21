module

public import LeanLibrary.ComplexDynamics.OrderedExteriorLift.Coordinates

/-! OrderedExteriorLift — Radial. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OrderedExteriorLift



open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t x y : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

def End (L : ℂ × ℂ → ℂ) (a x : ℝ) :=
  Tendsto (fun t => lifted L (loc t a)) (𝓝[>] (0:ℝ)) (𝓝 (loc 0 x))

def time (s : unitInterval) := -Real.log s.val / (2*Real.pi)

theorem time_limit : Tendsto time (𝓝[≠] (1 : unitInterval)) (𝓝[>] 0) := by
  obtain ⟨hl,hh⟩ := tendsto_nhdsWithin_iff.mp radial_time_limit
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have he := hl.div_const (2*Real.pi)
    rw [zero_div] at he
    exact he
  · filter_upwards [hh] with s hs
    exact div_pos hs (by positivity)

theorem time_eq : ∀ᶠ s in 𝓝[≠] (1 : unitInterval), ∀ a : ℝ,
    wire (loc (time s) a) = radiusArg (direction a) s := by
  have hp : ∀ᶠ (s : unitInterval) in 𝓝[≠] (1 : unitInterval), 0 < (s:ℝ) :=
    (continuous_subtype_val.continuousWithinAt (x := (1 : unitInterval))).eventually
      (lt_mem_nhds (show (0:ℝ) < ((1:unitInterval):ℝ) from one_pos))
  filter_upwards [hp] with s hs a
  rw [wire_ray,loc_re,loc_im,radiusPoint,time,mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0),
    neg_neg,Real.exp_log hs,mul_comm,radiusArg]

theorem End.radial (ha : End L a x) (h : ChordLog E L) (hd : DirectDisk E) :
    RadialEnd E (direction a) (direction x) := by
  refine ⟨direction_norm _,direction_norm _,?_⟩
  have ht := ((show Continuous wire by unfold wire;fun_prop).tendsto _).comp
    (Tendsto.comp ha time_limit)
  rw [wire_ray,loc_im,loc_re,mul_zero,radiusPoint,neg_zero,Real.exp_zero,ofReal_one,mul_one] at ht
  apply ht.congr'
  filter_upwards [time_eq,time_limit.eventually self_mem_nhdsWithin] with s hs hp
  exact (lifted_eq h hd (show 0 < (loc (time s) a).re by rw [loc_re];exact hp)).trans
    (congrArg E (hs a))

theorem lifted_height (L : ℂ × ℂ → ℂ) (t a : ℝ) :
    (lifted L (loc t a)).im = a - (read L (loc t a)).im / (2*Real.pi) := by
  rw [lifted,sub_im,loc_im,← ofReal_ofNat (n:=2),← ofReal_mul,div_ofReal_im]

theorem End.read_limit (ha : End L a x) :
    Tendsto (fun s => (read L (loc (time s) a)).im) (𝓝[≠] (1 : unitInterval))
      (𝓝 ((a-x)*(2*Real.pi))) := by
  have hh := (continuous_im.tendsto _).comp (Tendsto.comp ha time_limit)
  rw [loc_im] at hh
  refine ((hh.const_sub a).mul_const (2*Real.pi)).congr (fun s => ?_)
  simp only [comp_apply,lifted_height,sub_sub_cancel,div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]

end LeanLibrary.OrderedExteriorLift
