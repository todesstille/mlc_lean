module

public import LeanLibrary.ComplexDynamics.Tuning.DirectTransfer

/-! The induced angular map of a straightening is weakly cyclically ordered. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.HybridRigidity LeanLibrary.DirectMotion
open LeanLibrary.RayReciprocity LeanLibrary.KernelEdges LeanLibrary.ClosedRay
open LeanLibrary.PositiveOrientation LeanLibrary.RayOrder LeanLibrary.DynamicalRays
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.ExternalEscape LeanLibrary.CanonicalRays LeanLibrary.Surgery Bornology
variable {E : ℂ → ℂ} {L : ℂ × ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

theorem AccessImage.radial (h : AccessImage c d H u v) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    RadialEnd (diskTransfer c d H) u v := by
  refine ⟨hu,hv,?_⟩
  apply (Tendsto.comp h radial_time_limit).congr'
  have hp : ∀ᶠ (s : unitInterval) in 𝓝[≠] (1 : unitInterval), 0 < (s:ℝ) :=
    (continuous_subtype_val.continuousWithinAt (x := (1 : unitInterval))).eventually
      (lt_mem_nhds (show (0:ℝ) < ((1:unitInterval):ℝ) from one_pos))
  filter_upwards [hp] with s hs
  have hn : radiusArg u s ≠ 0 := norm_ne_zero_iff.mp ((radius_norm hu s).trans_ne hs.ne')
  have he : radiusPoint u (-Real.log s.val) = radiusArg u s := by
    rw [radiusPoint,neg_neg,Real.exp_log hs,mul_comm,radiusArg]
  simp only [comp_apply,disk_transfer_eq hn,dynRay,he]

theorem AccessMap.order {A : ℂ → ℂ} (ha : AccessMap α β m c d H A)
    (hh : Realizes ((quadraticMap c)^[m+1]) (LeanLibrary.TrappedReturn.trapped c (m+1) U) d H)
    (hu : u ∈ angularCantor α β m) (hv : v ∈ angularCantor α β m)
    (hw : w ∈ angularCantor α β m) (hi : A u ≠ A v) (hj : A v ≠ A w) (hk : A w ≠ A u) :
    cyclicSum (A u) (A v) (A w) = cyclicSum u v w := by
  obtain ⟨x,hx,hx'⟩ := hh.topological.filled_image.symm.subset (critical_filled ha.target.parameter)
  have he := oriented_transfer ha.source.parameter ha.target.parameter hh.plane
    (image_outside hh.topological) hx.1 (hx'.symm ▸ critical_filled ha.target.parameter :
      H x ∈ filled d)
  have hr (a : ℂ) (h : a ∈ angularCantor α β m) :=
    (ha.limit _ h).radial (cantor_unit h) (ha.unit h)
  exact he.cyclic_order (hr u hu) (hr v hv) (hr w hw)
    (ne_of_apply_ne _ hi) (ne_of_apply_ne _ hj) (ne_of_apply_ne _ hk) hi hj hk

end LeanLibrary.Tuning
