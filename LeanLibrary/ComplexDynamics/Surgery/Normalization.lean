module

public import LeanLibrary.ComplexDynamics.Surgery.Affine
public import LeanLibrary.ComplexDynamics.HybridRigidity.Result

/-! Quadratic normal form and its action on the filled set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open Polynomial LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet
  LeanLibrary.MarkedStraightening LeanLibrary.PolynomialLikeReturn
variable {K D V : Set ℂ} {P Q : ℂ[X]} {α β c : ℂ}

def affine (α β : ℂ) (hα : α ≠ 0) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ α hα).trans (Homeomorph.addRight β)

theorem normal_form (hd : P.natDegree = 2) :
    ∃ (α β c : ℂ) (hα : α ≠ 0), Semiconj (affine α β hα)
      (fun z => P.eval z) (fun z => (quadraticPoly c).eval z) := by
  let α := P.coeff 2
  let β := P.coeff 1 / 2
  have hn : α ≠ 0 := by
    change P.coeff 2 ≠ 0
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hd)
  refine ⟨α,β,α * P.coeff 0 + β - β^2,hn,fun z => ?_⟩
  change α * P.eval z + β = (quadraticPoly _).eval (α*z+β)
  rw [eval_quadraticPoly,eval_eq_sum_range,hd]
  simp only [quadraticMap,Finset.sum_range_succ,Finset.sum_range_zero,α,β]
  ring

theorem maps_filled (h : Semiconj H (fun z => P.eval z) (fun z => Q.eval z)) :
    MapsTo H P.filledJuliaSet Q.filledJuliaSet := by
  intro z hz
  apply mem_filledJuliaSet_iff.mpr
  apply ((mem_filledJuliaSet_iff.mp hz).isCompact_closure.image H.continuous).isBounded.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨_,subset_closure (mem_range_self n),h.iterate_right n z⟩

theorem conjugate_filled (h : Semiconj H (fun z => P.eval z) (fun z => Q.eval z)) :
    H '' P.filledJuliaSet = Q.filledJuliaSet := by
  have hi : Semiconj H.symm (fun z => Q.eval z) (fun z => P.eval z) := by
    intro w
    obtain ⟨z,rfl⟩ := H.surjective w
    simp only [← h z,H.symm_apply_apply]
  exact Subset.antisymm (maps_filled h).image_subset
    fun w hw => ⟨H.symm w,maps_filled hi hw,H.apply_symm_apply w⟩

theorem affine_direct {x : ℂ} (h : DirectAt f K x) (hα : α ≠ 0) (β : ℂ) :
    DirectAt (fun z => α * f z + β) K x := by
  obtain ⟨U,l,hu,hs,hc,he⟩ := h
  refine ⟨U,fun z => Complex.log α + l z,hu,hs,continuousOn_const.add hc,fun z hz => ?_⟩
  rw [Complex.exp_add,Complex.exp_log hα,he _ hz,add_sub_add_right_eq_sub,
    ← mul_sub,mul_div_assoc]

theorem affine_inverse {C : ℝ} (hg : ∀ L : Set ℂ, IsBounded L → Controlled C L g)
    (hα : α ≠ 0) (β : ℂ) (hb : IsBounded K) : Controlled C K (g ∘ (affine α β hα).symm) := by
  have he : ⇑(affine α β hα).symm = fun z => α⁻¹ * (z - β) := by
    funext z
    apply (affine α β hα).injective
    rw [Homeomorph.apply_symm_apply]
    change z = α * (α⁻¹ * (z - β)) + β
    rw [mul_inv_cancel_left₀ hα,sub_add_cancel]
  have hi := (affine α β hα).symm.injective
  rw [he] at hi ⊢
  refine conformal_pre hg (by fun_prop) (by fun_prop) hi (fun x => ?_) hb
  simpa [deriv_const_mul] using inv_ne_zero hα

/-- Normalize any degree-two hybrid straightening by an affine map.
The same change of coordinates takes the entire filled set to the
quadratic filled set, also in the disconnected case. -/
theorem normalize (hd : P.natDegree = 2)
    (hq : PlaneQC H)
    (hh : HybridStraightening f K P H.toOpenPartialHomeomorph) :
    ∃ (c : ℂ) (G : ℂ ≃ₜ ℂ),
      PlaneQC G ∧
      HybridStraightening f K (quadraticPoly c) G.toOpenPartialHomeomorph := by
  obtain ⟨α,β,c,hα,he⟩ := normal_form hd
  let G := H.trans (affine α β hα)
  have hq' : PlaneQC G := by
    obtain ⟨C,hC,hb⟩ := hq.bound
    exact ⟨⟨C,hC,fun L hL =>
      ⟨affine_qc (hb L hL).1 hα β,affine_inverse (fun S hs => (hb S hs).2) hα β hL⟩⟩,
      fun L x hx => affine_direct (hq.direct L x hx) hα β⟩
  have hdeg : 2 ≤ (quadraticPoly c).natDegree := (natDegree_quadraticPoly c).ge
  refine ⟨c,G,hq',⟨?_,?_⟩,fun x hx => affine_direct (hh.positive x hx) hα β,
    affine_trace hh.trace α β,(hq'.local_bounds (isCompact_filledJuliaSet hdeg).isBounded).2⟩
  · change (affine α β hα ∘ H) '' K = _
    have him : H '' K = P.filledJuliaSet := hh.filled_image
    rw [image_comp,him,conjugate_filled he]
  · obtain ⟨U,hu,hk,_,_,hp⟩ := hh.conjugates
    refine ⟨U,hu,hk,subset_univ _,mapsTo_univ _ _,fun z hz => ?_⟩
    exact (congrArg (affine α β hα) (hp z hz)).trans (he (H z))

end LeanLibrary.Surgery
