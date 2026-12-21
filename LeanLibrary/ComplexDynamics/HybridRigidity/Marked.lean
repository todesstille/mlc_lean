module

public import LeanLibrary.ComplexDynamics.HybridRigidity.Uniqueness
public import LeanLibrary.ComplexDynamics.MarkedStraightening.Result
import LeanLibrary.ComplexDynamics.MilnorGeometry.Result

/-! Application to the previously defined plane straightenings and orientation test. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology

variable {V U W : Opens ℂ} {f g : ℂ → ℂ} {D A : ℂ → ℂ →L[ℝ] ℂ}

open Polynomial LeanLibrary.MarkedStraightening LeanLibrary.DirectMotion
  LeanLibrary.PositiveOrientation LeanLibrary.DiskRadical
open scoped Polynomial

variable {p : ℂ → ℂ} {K : Set ℂ} {c c' : ℂ} {F G : ℂ ≃ₜ ℂ} {r : ℝ}

theorem chart_of_straightens (h : Straightens p K c F) :
    Chart p K (quadraticPoly c) F.toOpenPartialHomeomorph := by
  obtain ⟨U,hu,hi,he⟩ := h.conjugates
  refine ⟨h.filled_image,U,hu,hi,subset_univ _,mapsTo_univ _ _,fun z hz => ?_⟩
  rw [eval_quadraticPoly]
  exact he z hz

/-- An escaping critical point is impossible in a connected quadratic
exterior. The antipodal point in the power coordinate would give a
second preimage of the critical value. -/
theorem critical_mem (hc : IsConnected (quadraticPoly c).filledJuliaSet) :
    (0:ℂ) ∈ (quadraticPoly c).filledJuliaSet := by
  by_contra hn
  obtain ⟨E⟩ := exterior_exists (natDegree_quadraticPoly c ▸ le_rfl : 2 ≤ (quadraticPoly c).natDegree) hc
  obtain ⟨a,_,he⟩ := E.power le_rfl (natDegree_quadraticPoly c)
  obtain ⟨hz,h0⟩ := E.back (x:=0) hn
  have hw : -E.coord 0 ∈ puncturedBall := by
    refine ⟨?_,neg_ne_zero.mpr (disk_ne hz)⟩
    simpa only [unitBall,mem_ball,dist_zero_right,norm_neg] using disk_lt hz
  have hout (z : ℂ) (h : z ∈ puncturedBall) :
      (quadraticPoly c).eval (E.point z) ∈ (quadraticPoly c).filledJuliaSetᶜ :=
    mt (eval_mem _ _).mp (E.out h).1
  have h := E.coordInj (hout _ hw) (hout _ hz)
    (by rw [he _ hw,he _ hz,neg_sq])
  simp only [h0,eval_quadraticPoly,quadraticMap,add_left_inj,zero_pow (by decide : 2 ≠ 0),
    sq_eq_zero_iff] at h
  have h' := E.inj hw hz (h.trans h0.symm)
  exact disk_ne hz (neg_eq_self.mp h')

theorem marked_unique_direct (hk : IsConnected K) (hF : Straightens p K c F)
    (hG : Straightens p K c' G) (ta : TraceOn K F) (tb : TraceOn K G)
    (hq : QCOn (quadraticPoly c).filledJuliaSet F.symm) (hd : Direct (transition F G)) :
    c = c' ∧ EqOn F G K := by
  have h := chart_of_straightens hF
  have h' := chart_of_straightens hG
  have hc := h.connected hk
  have hzero := critical_mem hc
  have ht : DirectOn (transition F G) univ (quadraticPoly c).filledJuliaSet := by
    obtain ⟨l,hl,he⟩ := hd
    have hi : univ ∩ (quadraticPoly c).filledJuliaSetᶜ ⊆ puncturedPlane :=
      fun z hz e => hz.2 ((show z = 0 from e).symm ▸ hzero)
    exact ⟨0,hzero,l,hl.mono hi,fun z hz => by rw [he _ (hi hz),sub_zero]⟩
  have hg := compare_charts h h' (by simp) ta tb hq isOpen_univ (subset_univ _) ht
  obtain ⟨he,ha⟩ := quadratic_rigidity hc (h'.connected hk) hg
  refine ⟨he,fun z hz => ?_⟩
  have hb : F z = G (F.symm (F z)) :=
    ha (show F z ∈ (quadraticPoly c).filledJuliaSet from h.filled_image ▸ mem_image_of_mem F hz)
  rwa [F.symm_apply_apply] at hb

/-- Part I, §5.3: parameter identification and simultaneous agreement on
the entire filled set, hence on every marked cycle contained in it. -/
theorem marked_unique (hk : IsConnected K) (hF : Straightens p K c F)
    (hG : Straightens p K c' G) (ta : TraceOn K F) (tb : TraceOn K G)
    (hq : QCOn (quadraticPoly c).filledJuliaSet F.symm)
    (hr : 0 < r) (hw : windingOne (transition F G) r) :
    c = c' ∧ EqOn F G K :=
  marked_unique_direct hk hF hG ta tb hq (positive_transition hr hw)

/-- In a comparison with an already marked parameter, membership in M
for that parameter alone suffices. -/
theorem marked_unique_of_mem (hc : c ∈ mandelbrotSet) (hF : Straightens p K c F)
    (hG : Straightens p K c' G) (ta : TraceOn K F) (tb : TraceOn K G)
    (hq : QCOn (quadraticPoly c).filledJuliaSet F.symm)
    (hr : 0 < r) (hw : windingOne (transition F G) r) :
    c = c' ∧ EqOn F G K := by
  obtain ⟨g,hg⟩ := LeanLibrary.ExternalUniformization.exterior_chart hc
  have hh := LeanLibrary.MilnorGeometry.connected_filled hg
  rw [← hF.filled_image] at hh
  have he : F.symm '' (F '' K) = K := by
    rw [image_image]
    simpa only [Function.comp_def,Function.id_def,Homeomorph.symm_apply_apply] using (image_id K)
  have hk := hh.image F.symm F.symm.continuous.continuousOn
  rw [he] at hk
  exact marked_unique hk hF hG ta tb hq hr hw

end LeanLibrary.HybridRigidity
