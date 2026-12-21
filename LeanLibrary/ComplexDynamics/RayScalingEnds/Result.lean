module

public import LeanLibrary.ComplexDynamics.RayScalingEnds.Scale

/-! RayScalingEnds — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayScalingEnds

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.DynamicalRays LeanLibrary.RayOrder LeanLibrary.KernelEdges
open LeanLibrary.ClosedRay LeanLibrary.Tuning LeanLibrary.ExteriorPolygon
open LeanLibrary.SideRectangles
variable {E J : ℂ → ℂ} {L : ℂ × ℂ → ℂ} {z w u v : ℂ} {a b t x y : ℝ}
open LeanLibrary.ExternalCoordinate LeanLibrary.RayReciprocity LeanLibrary.OrientedSectors

open LeanLibrary.OrderedExteriorLift
variable {f g : ℝ → ℂ} {η : ℝ} {m : ℤ}

theorem scale (hp : 0 < η) : Tendsto (fun t => η*t) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hh := (show Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul η
    rw [mul_zero] at hh
    exact hh
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hp ht

theorem unscale {u : ℂ} (hp : 0 < η) (h : Tendsto (fun t => f (η*t)) (𝓝[>] (0:ℝ)) (𝓝 u)) :
    Tendsto f (𝓝[>] 0) (𝓝 u) := by
  apply (h.comp (scale (inv_pos.mpr hp))).congr
  exact fun x => congrArg f (mul_inv_cancel_left₀ hp.ne' _)

def rail (L : ℂ × ℂ → ℂ) (a t : ℝ) := lifted L (loc t a)

theorem rail_cont (h : ChordLog E L) (a : ℝ) : ContinuousOn (rail L a) (Ioi 0) :=
  (lifted_cont h).comp (f:=fun t => loc t a) (by unfold loc;fun_prop)
    (fun t ht => by change 0 < (loc t a).re;rw [loc_re];exact ht)

def Step (L : ℂ × ℂ → ℂ) (η b a : ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), wire (rail L b (η*t)) ^ 2 = wire (rail L a t)

theorem Step.shift (he : Step L η b a) (h : ChordLog E L) (hp : 0 < η) :
    ∃ m : ℤ, ∀ᶠ t in 𝓝[>] (0:ℝ), 2*rail L b (η*t) = rail L a t + m*I := by
  refine eventual (continuousOn_const.mul ((rail_cont h b).comp (f:=fun t => η*t)
    (by fun_prop) (fun _ ht => mul_pos hp ht))) (rail_cont h a) ?_
  exact he.mono (fun _ hh => (wire_double _).trans hh)

theorem Step.outer (he : Step L η a a) (h : ChordLog E L) (hp : 0 < η) (hs : η < 1) :
    ∃ m : ℤ, End L a m := by
  obtain ⟨m,hm⟩ := he.shift h hp
  have ht := converge hp hs (rail_cont h a) hm
  refine ⟨m,?_⟩
  rw [End,loc,ofReal_zero,zero_add,ofReal_intCast]
  exact ht

theorem Step.child (he : Step L η b a) (h : ChordLog E L) (hp : 0 < η)
    (ha : End L a x) :
    ∃ m : ℤ, End L b ((x+m)/2) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), 2*rail L b (η*t) = rail L a t + m*I := by
  obtain ⟨m,hm⟩ := he.shift h hp
  refine ⟨m,?_,hm⟩
  have hx : Tendsto (rail L a) (𝓝[>] 0) (𝓝 (loc 0 x)) := ha
  have ht := (hx.add_const (m*I)).div_const (2:ℂ)
  rw [show (loc 0 x+m*I)/2 = loc 0 ((x+m)/2) by unfold loc;push_cast;ring] at ht
  apply unscale (f:=rail L b) hp
  exact ht.congr' (hm.mono (fun t he => by rw [← he,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]))

end LeanLibrary.RayScalingEnds
