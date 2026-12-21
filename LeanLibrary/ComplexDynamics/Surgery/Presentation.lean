module

public import LeanLibrary.ComplexDynamics.Surgery.Winding
public import LeanLibrary.ComplexDynamics.Surgery.Plane

/-! Construction of the analytic collar from compact pullback data and one regular fiber. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.ReturnFilledSet
variable {A B D : Set ℂ} {X : Exterior A} {Y : Exterior B} {d : ℕ} {q : ℂ → ℂ}
  {M r s t : ℝ} {σ : ℝ → ℝ} {z : ℂ}

structure Presentation (f : ℂ → ℂ) (D A B : Set ℂ) (d : ℕ) : Prop where
  domain : IsOpen D
  simple : IsSimplyConnected D
  holomorphic : DifferentiableOn ℂ f D
  inner : A ⊆ D
  outer : D ⊆ B
  exact_preimage : ∀ z ∈ D, f z ∈ B ↔ z ∈ A
  fiber : ∃ y ∈ B, Fiber f D y d

theorem Presentation.trace (e : Presentation f D A B d) (X : Exterior A) (Y : Exterior B) :
    Tendsto (fun z => ‖Y.coord (f (X.point z))‖) rim (𝓝 1) := by
  have hh : ∀ᶠ z in rim, f (X.point z) ∈ Bᶜ := by
    filter_upwards [rim_disk,X.near e.domain e.inner] with z hz hz' using
      mt (e.exact_preimage _ hz').mp (X.out hz).1
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨U,hu,hB,h⟩ := Y.edge hr
    have hm : A ⊆ D ∩ f ⁻¹' U := fun z hz =>
      ⟨e.inner hz,hB ((e.exact_preimage _ (e.inner hz)).mpr hz)⟩
    have hn := X.near (e.holomorphic.continuousOn.isOpen_inter_preimage e.domain hu) hm
    filter_upwards [hh,hn] with z hz hz' using h _ hz'.2 hz
  · exact fun _ hr => hh.mono fun _ hz => (disk_lt (Y.back hz).1).trans hr

theorem Presentation.prepare (e : Presentation f D A B d) (hd : 0 < d)
    (X : Exterior A) (Y : Exterior B) :
    ∃ (q : ℂ → ℂ) (t : ℝ), Frame X B D t ∧ Collar X Y f d q t := by
  obtain ⟨r,hr,ht,hu⟩ := X.band e.domain e.inner
  obtain ⟨y,hy,h⟩ := e.fiber
  obtain ⟨q,hq,he⟩ := outer_log hd e.domain e.simple e.holomorphic h hy e.exact_preimage X Y hr hu
  have hg (z) (hz : z ∈ outerBand r) : f (X.point z) ∈ Bᶜ :=
    mt (e.exact_preimage _ (hu hz)).mp (X.out
      (show z ∈ puncturedBall from ⟨mem_ball_zero_iff.mpr hz.2,norm_pos_iff.mp (hr.trans hz.1)⟩)).1
  have hi (z) (hz : z ∈ outerBand r) : ‖z^d * Complex.exp (q z)‖ < 1 := by
    rw [he z hz]
    exact disk_lt (Y.back (hg z hz)).1
  have hl : Tendsto (fun z => (q z).re) rim (𝓝 0) := by
    have ht' := ((e.trace X Y).log one_ne_zero).sub ((rim_norm.pow d).log (by simp))
    rw [one_pow,Real.log_one,sub_zero] at ht'
    refine ht'.congr' ?_
    filter_upwards [eventual_band ht] with z hz
    rw [← he z hz,norm_mul,norm_pow,Complex.norm_exp,Real.log_mul
      (by exact pow_ne_zero _ (hr.trans hz.1).ne') (by positivity),Real.log_exp,add_sub_cancel_left]
  obtain ⟨r',ht',h'⟩ := near_radius (eventual_slope hr ht hq hl hi)
  obtain ⟨t,h₁,h₂⟩ := exists_between (max_lt ht ht')
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₁
  have hsub : outerBand t ⊆ outerBand r := fun _ hz => ⟨h₃.trans hz.1,hz.2⟩
  have hD : tube X r ⊆ D := by
    intro w hw
    by_cases hw' : w ∈ A
    · exact e.inner hw'
    simpa only [(X.back hw').2] using
      hu (show X.coord w ∈ outerBand r from ⟨hw hw',disk_lt (X.back hw').1⟩)
  have hu' : tube X t ⊆ D := fun _ h => hD fun hn => h₃.trans (h hn)
  refine ⟨q,t,⟨hu',hu'.trans e.outer,fun z hz => ?_⟩,
    hr.trans h₃,h₂,hq.mono hsub,fun z hz => h' z (h₄.trans hz.1) hz.2,
    fun z hz => hi _ (hsub hz),fun z hz => ?_⟩
  · exact lt_of_le_of_lt (le_of_not_gt fun h => hz (e.outer (hD fun _ => h))) h₃
  · rw [he _ (hsub hz),(Y.back (hg _ (hsub hz))).2]

theorem Presentation.stays {E : Set ℂ} (e : Presentation f D A B d) (hA : A ⊆ E) (he : E ⊆ D) :
    staysIn f E = staysIn f D := by
  ext z
  exact ⟨fun h n => he (h n),fun h n => hA ((e.exact_preimage _ (h n)).mp
    (e.outer (by rw [← iterate_succ_apply' f n]; exact h _)))⟩

/-- With the two exterior charts available, no extension, annular
interpolation, boundary differentiability or winding data are required. -/
theorem Presentation.straighten (e : Presentation f D A B d)
    (X : Exterior A) (Y : Exterior B) (hd : 2 ≤ d) :
    ∃ (H : ℂ ≃ₜ ℂ) (P : Polynomial ℂ), P.natDegree = d ∧
      PlaneQC H ∧
      HybridStraightening f (staysIn f D) P H.toOpenPartialHomeomorph := by
  obtain ⟨q,t,he,hc⟩ := e.prepare (by omega) X Y
  obtain ⟨s,G,c,hm⟩ := hc.model (by omega)
  obtain ⟨H,P,k,hk,hg,hh⟩ := hm.straighten hd he e.domain e.holomorphic
  rw [e.stays (mem_tube X s) (he.shrink hm.lt.le)] at hh
  obtain ⟨_,_,_,_,_,_,hμ,_,_,hp,_,hH⟩ := hg.structureData
  exact ⟨H,P,hg.degree,plane_of_solution hH hμ hk hp.le,hh⟩

end LeanLibrary.Surgery
