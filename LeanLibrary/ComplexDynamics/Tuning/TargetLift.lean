module

public import LeanLibrary.ComplexDynamics.Tuning.InverseTrace

/-! Lifting an arbitrary sequence to small deformations of its limiting target. -/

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

variable {A : ℂ → ℂ ≃ₜ ℂ} {b₀ ε : ℕ → ℂ} {L : ℕ → ℂ ≃ₜ ℂ}

/-- Small lifts exist even at a branch value. No holomorphic inverse
to the parameter map, or choice of a particular branch, is required. -/
theorem Deformation.lift (h : Deformation t μ A) (hn : moved t A 1 ≠ t)
    (ht : Tendsto b₀ atTop (𝓝 t)) :
    ∃ (s : ℕ → ℕ) (ε : ℕ → ℂ), Tendsto s atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ i, ‖ε i‖ ≤ 1 ∧ moved t A (ε i) = b₀ (s i) := by
  have ha := h.param.1.analyticAt (closedBall_mem_nhds _ one_pos)
  have ho : 𝓝 t ≤ Filter.map (moved t A) (𝓝 0) := by
    rcases ha.eventually_constant_or_nhds_le_map_nhds with he|ho
    · exact (hn ((disk_constant h.param.1 he).trans h.param.2)).elim
    rwa [h.param.2] at ho
  obtain ⟨r,_,hr,hlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have he (i : ℕ) : ∃ n ≥ i, ∃ z : ℂ, ‖z‖ ≤ r i ∧ ‖z‖ ≤ 1 ∧ moved t A z = b₀ n := by
    have hu := ho (image_mem_map (m:=moved t A)
      (closedBall_mem_nhds (0:ℂ) (lt_min (hr i) one_pos)))
    obtain ⟨n,hn,z,hz,hz'⟩ := ((eventually_ge_atTop i).and (ht.eventually hu)).exists
    obtain ⟨ha,hb⟩ := le_min_iff.mp (mem_closedBall_zero_iff.mp hz)
    exact ⟨n,hn,z,ha,hb,hz'⟩
  choose s hs ε he hi using he
  exact ⟨s,ε,tendsto_atTop_mono hs tendsto_id,
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) he hlim),hi⟩

theorem Deformation.near_identity (h : Deformation t μ A) (hk : k < 1)
    (hd : Data μ k R) (ht : Tendsto ε atTop (𝓝 0)) (hb : ∀ i, ‖ε i‖ ≤ 1) :
    TendstoLocallyUniformly (fun i => ⇑(A (ε i))) id atTop := by
  have hz : ‖(0:ℂ)‖ ≤ 1 := by simp
  obtain ⟨p,u,v,hp,hs⟩ := (h.data 0 hz).2.1
  have he (z) : Tendsto (fun n => (ε n • μ) z) atTop (𝓝 (((0:ℂ) • μ) z)) :=
    ht.smul tendsto_const_nhds
  have hh := (continuous_dependence (f:=fun i => A (ε i)) hk (disk_data hd hz)
    (fun i => disk_data hd (hb i)) (.of_forall he) (fun i => (h.data _ (hb i)).2.1) hp hs).1
  rwa [h.start] at hh

theorem inverse_sequence (hL : ∀ i, PlaneQC (L i))
    (hC : 1 ≤ C) (hB : ∀ i, Bound (L i).symm C)
    (ht : TendstoLocallyUniformly (fun i z => L i z) G atTop)
    {Z : ℕ → ℂ} (hz : Tendsto Z atTop (𝓝 x)) :
    Tendsto (fun i => (L i).symm (Z i)) atTop (𝓝 (G.symm x)) := by
  obtain ⟨δ,hδ,hu⟩ := relative_uniform hC
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  let y := G.symm x
  obtain ⟨w,hw,hn⟩ := ((show ∀ᶠ w in 𝓝[≠] y, w ∈ ball y r from
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hr)).and self_mem_nhdsWithin).exists
  have ha (u : ℂ) : Tendsto (fun i => L i u) atTop (𝓝 (G u)) :=
    ht.tendsto_comp G.continuous.continuousAt tendsto_const_nhds
  have hx : G y = x := G.apply_symm_apply x
  have hh : ‖x - G y‖ < δ * ‖G w - G y‖ := by
    rw [← hx,sub_self,norm_zero]
    exact mul_pos hδ (norm_pos_iff.mpr (sub_ne_zero.mpr (G.injective.ne hn)))
  have he := ((hz.sub (ha y)).norm).eventually_lt
    (((ha w).sub (ha y)).norm.const_mul δ) hh
  filter_upwards [he] with i hi
  have ht := hu (inverse_plane (hL i)) (hB i) (L i y) (L i w) (Z i) hi
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at ht
  rw [mem_ball,dist_eq_norm] at hw
  rw [dist_eq_norm]
  exact ht.trans (by linarith)

theorem moving_inverse (h : Deformation t μ A) (hk : k < 1)
    (hd : Data μ k R) (he : Tendsto ε atTop (𝓝 0)) (hb : ∀ i, ‖ε i‖ ≤ 1)
    (hL : ∀ i, PlaneQC (L i)) (hC : 1 ≤ C) (hB : ∀ i, Bound (L i).symm C)
    (ht : TendstoLocallyUniformly (fun i z => L i z) G atTop) :
    TendstoLocallyUniformly (fun i z => (L i).symm (centered (A (ε i)) z)) G.symm atTop := by
  have hi := h.near_identity hk hd he hb
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK =>
    Metric.tendstoUniformlyOn_iff.mpr fun r hr => ?_
  rw [eventually_atTop]
  by_contra! hh
  choose n hn z hz hx using hh
  obtain ⟨x,_,s,hs,hl⟩ := hK.tendsto_subseq hz
  have hm := (tendsto_atTop_mono hn tendsto_id).comp hs.tendsto_atTop
  have hu := local_subsequence hi hm
  have hv := (hu.tendsto_comp continuousAt_id hl).sub
    (hu.tendsto_comp continuousAt_id (tendsto_const_nhds (x:=(0:ℂ))))
  simp only [id_eq,sub_zero] at hv
  have hf := inverse_sequence (L:=L ∘ (n ∘ s)) (fun i => hL _) hC (fun i => hB _)
    (local_subsequence ht hm) hv
  have hg := ((G.symm.continuous.tendsto x).comp hl).dist hf
  rw [dist_self] at hg
  obtain ⟨i,hi⟩ := (hg.eventually (gt_mem_nhds hr)).exists
  exact (hx (s i)).not_gt hi

theorem centered_bound (h : Solution μ p H u v) (hd : Data μ k R) (hk : k < 1)
    (hp : 2 ≤ p) : Bound (centered H) ((1+(k:ℝ))/(1-k)) := by
  let G := H.trans (affine 1 (-(H 0)) one_ne_zero)
  have he : centered H = G := Homeomorph.ext fun z => by
    change H z + -(H 0) = 1 * H z + -(H 0)
    rw [one_mul]
  rw [he]
  exact fun _ hh => affine_qc (solution_controlled h hd hk hp hh) one_ne_zero _

theorem moving_trace {F : ℕ → ℂ → ℂ} {D : ℕ → Set ℂ}
    (h : Deformation t μ A) (hk : k < 1)
    (hd : Data μ k R) (hn : moved t A 1 ≠ t)
    (hL : ∀ i, Realizes (F i) (D i) (b₀ i) (L i))
    (hC : 1 ≤ C) (hB : ∀ i, Bound (L i).symm C) (hg : PlaneQC G)
    (ht : TendstoLocallyUniformly (fun i z => L i z) G atTop)
    (hb : Tendsto b₀ atTop (𝓝 t)) : TraceOn (filled t) G.symm := by
  obtain ⟨s,ε,hs,he,hε⟩ := h.lift hn hb
  have hc : 1 ≤ (1+(k:ℝ))/(1-k) := by
    have hu : (k:ℝ) < 1 := by exact_mod_cast hk
    exact (one_le_div (sub_pos.mpr hu)).mpr (by linarith [k.coe_nonneg])
  let J := fun i => (centered (A (ε i))).trans (L (s i)).symm
  have ht' := moving_inverse (L:=L ∘ s) h hk hd he (fun i => (hε i).1)
    (fun i => (hL (s i)).plane) hC (fun i => hB _) (local_subsequence ht hs)
  refine limit_trace (L:=J) (filled_compact t) (inverse_plane hg)
    (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hC hc)) ?_ ht' he ?_
  · intro i
    obtain ⟨hg,⟨p,u,v,hp,ha⟩,_⟩ := h.data _ (hε i).1
    exact compose_bound (centered_bound ha (disk_data hd (hε i).1) hk hp)
      (hB (s i)) hc hC (nonsingular (center_plane hg))
  · intro i
    obtain ⟨_,⟨p,u,v,hp,ha⟩,hf⟩ := h.data _ (hε i).1
    refine inverse_motion hk hd (hε i).1 hp ha (hL (s i)) ?_ (filled_compact t)
    rw [← (hε i).2]
    exact centered_filled hf

theorem realize_inverse_trace (hG : Straightens f K t G) (hg : PlaneQC G)
    (h : TraceOn (filled t) G.symm) : Realizes f K t G := by
  have he : G.symm '' filled t = K := by
    rw [← hG.filled_image,image_image,show (fun z => G.symm (G z)) = id from
      funext G.symm_apply_apply,image_id]
  have hi := inverse_trace (inverse_plane hg) (filled_compact t) he h
  obtain ⟨U,hu,hk,hf⟩ := hG.conjugates
  refine ⟨hg,⟨hG.filled_image,U,hu,hk,subset_univ _,mapsTo_univ _ _,?_⟩,
    fun z hz => hg.direct K z hz,hi,(hg.local_bounds (filled_compact t).isBounded).2⟩
  exact fun z hz => (hf z hz).trans (eval_quadraticPoly _ _).symm

end LeanLibrary.Tuning
