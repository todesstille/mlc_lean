module

public import LeanLibrary.ComplexDynamics.OrderedExteriorLift.Result

/-! Obtain an exact real address and a non-tangential cone from dyadic recurrence. -/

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

/-- The order of subtraction is fixed throughout: f = g + m*i. -/
theorem wire_diff : wire z = wire w ↔ ∃ m : ℤ, z = w + m*I := by
  rw [wire_equal,Int.fract_eq_fract]
  constructor
  · rintro ⟨he,m,hm⟩
    refine ⟨m,Complex.ext ?_ ?_⟩
    · simpa using he
    · simp
      linarith
  · rintro ⟨m,rfl⟩
    exact ⟨by simp,m,by simp⟩

theorem same {X : Type*} [TopologicalSpace X] {S : Set X} {A B : X → ℂ} {a : X}
    (hs : IsPreconnected S) (ha : a ∈ S) (hf : ContinuousOn A S) (hg : ContinuousOn B S)
    (he : ∀ t ∈ S, wire (A t) = wire (B t)) (h : A a = B a) : EqOn A B S := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hs
  have hc : (-(2*Real.pi:ℂ)) ≠ 0 := by
    exact neg_ne_zero.mpr (by exact_mod_cast (show (2:ℝ)*Real.pi ≠ 0 by positivity))
  have hl := Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuousOn_iff_continuous_domRestrict.mp (hf.const_mul (-(2*Real.pi:ℂ))))
    (continuousOn_iff_continuous_domRestrict.mp (hg.const_mul (-(2*Real.pi:ℂ))))
    (funext fun s => Subtype.ext (he s.val s.property)) (⟨a,ha⟩ : S) (congrArg _ h)
  exact fun t ht => mul_left_cancel₀ hc (congrFun hl (⟨t,ht⟩ : S))

theorem eventual (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (he : ∀ᶠ t in 𝓝[>] 0, wire (f t) = wire (g t)) :
    ∃ m : ℤ, ∀ᶠ t in 𝓝[>] 0, f t = g t + m*I := by
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨x,hx,hx'⟩ := exists_between hr
  obtain ⟨m,hm⟩ := wire_diff.mp (h ⟨hx,hx'⟩)
  have hc : EqOn f (fun t => g t + m*I) (Ioo 0 r) :=
    same isPreconnected_Ioo ⟨hx,hx'⟩ (hf.mono Ioo_subset_Ioi_self)
      ((hg.mono Ioo_subset_Ioi_self).add continuousOn_const)
      (fun t ht => (h ht).trans (wire_diff.mpr ⟨m,rfl⟩).symm) hm
  refine ⟨m,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht using hc ht

theorem wire_double (z : ℂ) : wire (2*z) = wire z ^ 2 := by
  rw [wire,wire,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end LeanLibrary.RayScalingEnds
