module

public import LeanLibrary.ComplexDynamics.Tuning.Limits

/-! Affine normalization of a common quadratic conjugacy domain via divided differences. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ReturnFilledSet LeanLibrary.ExteriorLogarithm
open LeanLibrary.WakePeriods LeanLibrary.ReturnConnectivity LeanLibrary.MarkedWake
open LeanLibrary.MilnorGeometry LeanLibrary.SatelliteNesting LeanLibrary.SatelliteTower
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.MilnorUniformization
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.ParabolicRoots
open LeanLibrary.HyperbolicLanding LeanLibrary.ReturnMembership LeanLibrary.MovingReturnBoundary
open LeanLibrary.CharacteristicGap LeanLibrary.FourRayReturn LeanLibrary.TrappedReturn
open LeanLibrary.WakeBoundary LeanLibrary.ReturnLocus LeanLibrary.WindowTransport
open LeanLibrary.ProperComponent LeanLibrary.PrimitiveParameter

variable {c d w t : ℂ} {m n : ℕ} {α β : ℝ} {D J : Set ℂ} {F : ℂ → ℂ}

open Polynomial LeanLibrary.MarkedStraightening
variable {Y : ℂ → ℂ → ℂ}

variable {A b : ℕ → ℂ} {L : ℕ → ℂ ≃ₜ ℂ}

variable {P : ℕ → ℂ ≃ₜ ℂ} {u₁ u₂ : ℕ → ℂ}

theorem three_points (hd : d ∈ mandelbrotSet) (hH : Straightens f K d H)
    (hu : IsOpen U) (hi : K ⊆ U) :
    ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ f x = f y ∧ f x ≠ f z := by
  obtain ⟨V,hv,hk,he⟩ := hH.conjugates
  have h0 := critical_filled hd
  rw [← hH.filled_image] at h0
  obtain ⟨z,hz,hz'⟩ := h0
  have hh : H '' (U ∩ V) ∈ 𝓝 (0:ℂ) :=
    (H.isOpenMap _ (hu.inter hv)).mem_nhds ⟨z,⟨hi hz,hk hz⟩,hz'⟩
  have hn := continuous_neg.tendsto (0:ℂ)
  rw [neg_zero] at hn
  obtain ⟨w,⟨⟨x,⟨hx,hx'⟩,h1⟩,⟨y,⟨hy,hy'⟩,h2⟩⟩,hw⟩ :=
    ((show ∀ᶠ w in 𝓝 (0:ℂ), w ∈ H '' (U ∩ V) ∧ -w ∈ H '' (U ∩ V) from
      inter_mem hh (hn.eventually hh)).filter_mono
        (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ)) |>.and self_mem_nhdsWithin).exists
  change w ≠ 0 at hw
  change H y = -w at h2
  refine ⟨x,hx,y,hy,z,hi hz,?_,?_,?_,?_,?_⟩
  · intro h
    apply hw
    rw [h] at h1
    linear_combination (h2 - h1)/2
  · exact fun h => hw (h1.symm.trans (h ▸ hz'))
  · intro h
    rw [h,hz'] at h2
    exact hw (neg_eq_zero.mp h2.symm)
  · apply H.injective
    simp [he x hx',he y hy',h1,h2,quadraticMap]
  · intro h
    have e := congrArg H h
    simp [he x hx',he z (hk hz),h1,hz',quadraticMap,hw] at e

theorem affine_limit (hl : TendstoLocallyUniformly (fun i z => P i z) G atTop)
    (h1 : Tendsto u₁ atTop (𝓝 x)) (h2 : Tendsto u₂ atTop (𝓝 y)) :
    TendstoLocallyUniformly (fun i z => u₁ i * P i z + u₂ i) (fun z => x * G z + y) atTop := by
  let T (H : ℂ ≃ₜ ℂ) : C(ℂ,ℂ) := ⟨H,H.continuous⟩
  have ht : Tendsto (T ∘ P) atTop (𝓝 (T G)) :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr hl
  have hc : Continuous (ContinuousMap.const ℂ (β:=ℂ)) := by fun_prop
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    ((((hc.tendsto x).comp h1).mul ht).add ((hc.tendsto y).comp h2))

theorem difference_limit
    (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (ha : Tendsto A atTop (𝓝 c)) (hl : TendstoLocallyUniformly (fun i z => P i z) G atTop)
    (hu : ∀ i, u₁ i ≠ 0) (hj : ∀ i z, L i z = u₁ i * P i z + u₂ i)
    (he : ∀ᶠ i in atTop, ∀ z ∈ U, L i (Y (A i) z) = quadraticMap (b i) (L i z))
    (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) :
    Tendsto (fun i => u₁ i * (P i x + P i y) + 2 * u₂ i) atTop
      (𝓝 ((G (Y c x) - G (Y c y))/(G x-G y))) := by
  have ht (w) : Tendsto (fun i => P i (Y (A i) w)) atTop (𝓝 (G (Y c w))) :=
    hl.tendsto_comp G.continuous.continuousAt
      ((hf.tendsto (c,w)).comp (ha.prodMk_nhds tendsto_const_nhds))
  have hs (w) : Tendsto (fun i => P i w) atTop (𝓝 (G w)) :=
    hl.tendsto_comp G.continuous.continuousAt tendsto_const_nhds
  refine (((ht x).sub (ht y)).div ((hs x).sub (hs y)) (sub_ne_zero.mpr
    (G.injective.ne hne))).congr' ?_
  filter_upwards [he] with i hi
  simp only [Pi.div_apply]
  apply (div_eq_iff (sub_ne_zero.mpr ((P i).injective.ne hne))).mpr
  apply mul_left_cancel₀ (hu i)
  have he1 := hi x hx
  have he2 := hi y hy
  simp only [hj,quadraticMap] at he1 he2
  linear_combination he1 - he2

/-- Two first differences recover the affine part of the normalized
chart. A simple fold in the base map rules out a vanishing slope. -/
theorem normalize_limit
    (hf : Continuous (fun w : ℂ × ℂ => Y w.1 w.2))
    (ha : Tendsto A atTop (𝓝 c)) (hd : d ∈ mandelbrotSet) (hH : Straightens (Y c) K d H)
    (hg : PlaneQC G) (hl : TendstoLocallyUniformly (fun i z => P i z) G atTop)
    (hn : ∀ i, u₁ i ≠ 0) (hj : ∀ i z, L i z = u₁ i * P i z + u₂ i)
    (ho : IsOpen U) (hi : K ⊆ U)
    (he : ∀ᶠ i in atTop, ∀ z ∈ U, L i (Y (A i) z) = quadraticMap (b i) (L i z)) :
    ∃ J : ℂ ≃ₜ ℂ, PlaneQC J ∧ TendstoLocallyUniformly (fun i z => L i z) J atTop := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,h1,h2⟩ := three_points hd hH ho hi
  have hu := difference_limit hf ha hl hn hj he hx hy hxy
  have hv := difference_limit hf ha hl hn hj he hx hz hxz
  rw [h1,sub_self,zero_div] at hu
  let a := ((G (Y c x) - G (Y c z))/(G x-G z))/(G z-G y)
  have hne := sub_ne_zero.mpr (G.injective.ne hyz.symm)
  have hα : a ≠ 0 := div_ne_zero (div_ne_zero (sub_ne_zero.mpr (G.injective.ne h2))
    (sub_ne_zero.mpr (G.injective.ne hxz))) hne
  have hs (w) : Tendsto (fun i => P i w) atTop (𝓝 (G w)) :=
    hl.tendsto_comp G.continuous.continuousAt tendsto_const_nhds
  have hα' : Tendsto u₁ atTop (𝓝 a) := by
    have hh := hv.sub hu
    rw [sub_zero] at hh
    refine (hh.div ((hs z).sub (hs y)) hne).congr' (.of_forall fun i => ?_)
    apply (div_eq_iff (sub_ne_zero.mpr ((P i).injective.ne hyz.symm))).mpr
    ring
  let b' := (0 - a * (G x + G y))/2
  have hβ : Tendsto u₂ atTop (𝓝 b') := by
    refine ((hu.sub (hα'.mul ((hs x).add (hs y)))).div_const 2).congr' (.of_forall fun i => ?_)
    ring
  refine ⟨G.trans (affine a b' hα),?_,?_⟩
  · obtain ⟨C,hC,hb⟩ := hg.bound
    exact ⟨⟨C,hC,fun V hV => ⟨affine_qc (hb V hV).1 hα b',
      affine_inverse (fun S hs => (hb S hs).2) hα b' hV⟩⟩,
      fun V x hx => affine_direct (hg.direct V x hx) hα b'⟩
  · simp only [hj]
    exact affine_limit hl hα' hβ

end LeanLibrary.Tuning
