module

public import LeanLibrary.ComplexDynamics.RayScalingEnds.Branch

/-! RayScalingEnds — Scale. -/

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

theorem decompose (hp : 0 < η) (hs : η < 1) (hr : 0 < b) (hx : x ∈ Ioc 0 b) :
    ∃ (n : ℕ) (u : ℝ), u ∈ Icc (η*b) b ∧ x = η^n*u := by
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hx.1 hr) ((div_le_one hr).mpr hx.2) hp hs
  rw [lt_div_iff₀ hr,pow_succ] at hl
  rw [div_le_iff₀ hr] at hu
  refine ⟨n,x/η^n,⟨?_,?_⟩,(mul_div_cancel₀ _ (by positivity)).symm⟩
  · rw [le_div_iff₀ (by positivity)]
    exact le_of_lt (by linarith)
  · rw [div_le_iff₀ (by positivity)]
    rwa [mul_comm b]

theorem iterates (hp : 0 < η) (hs : η < 1)
    (he : ∀ t ∈ Ioc 0 b, 2*f (η*t) = f t + u) (hx : x ∈ Ioc 0 b) (n : ℕ) :
    f (η^n*x) - u = (1/2:ℂ)^n*(f x-u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : η^n*x ∈ Ioc 0 b :=
      ⟨mul_pos (by positivity) hx.1,(mul_le_of_le_one_left hx.1.le
        (pow_le_one₀ hp.le hs.le)).trans hx.2⟩
    rw [pow_succ' η,mul_assoc,pow_succ',mul_assoc,← ih]
    linear_combination (1/2:ℂ) * (he _ h)

theorem converge (hp : 0 < η) (hs : η < 1) (hf : ContinuousOn f (Ioi 0))
    (he : ∀ᶠ t in 𝓝[>] 0, 2*f (η*t) = f t + u) :
    Tendsto f (𝓝[>] 0) (𝓝 u) := by
  obtain ⟨r,hr,he'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨b,hb,hb'⟩ := exists_between hr
  have hh (t) (ht : t ∈ Ioc 0 b) : 2*f (η*t) = f t + u :=
    he' ⟨ht.1,ht.2.trans_lt hb'⟩
  have hc : ContinuousOn (fun x => f x-u) (Icc (η*b) b) :=
    (hf.mono (show Icc (η*b) b ⊆ Ioi 0 from fun _ hz => (mul_pos hp hb).trans_le hz.1)).sub continuousOn_const
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const C
  rw [zero_mul] at ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < η^N*b),Ioo_mem_nhdsGT hb] with x hx hy
  obtain ⟨n,v,hv,rfl⟩ := decompose hp hs hb (Ioo_subset_Ioc_self hy)
  have hn : N ≤ n := by
    by_contra ht'
    have h := pow_le_pow_of_le_one hp.le hs.le (show n+1 ≤ N by omega)
    rw [pow_succ] at h
    exact hx.2.not_ge ((mul_le_mul_of_nonneg_right h hb.le).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hv.1 (by positivity)))
  rw [dist_eq_norm,iterates hp hs hh ⟨(mul_pos hp hb).trans_le hv.1,hv.2⟩,
    norm_mul,norm_pow,norm_div,norm_one,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (hC v hv) (by positivity)).trans_lt (hN n hn)

end LeanLibrary.RayScalingEnds
