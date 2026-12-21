module

public import LeanLibrary.ComplexDynamics.EscapePaths.Erasure

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

local notation "J" => unitInterval
variable {α : Type*} [MetricSpace α] {γ : J → α} {K : Set J} {a b : J}


/-- The trace up to a retained time, with the erased loops omitted. -/
def traced (γ : J → α) (K : Set J) (t : J) := γ '' (K ∩ Iic t)

omit [MetricSpace α] in
theorem Retained.nonempty (h : Retained γ K) (t : J) : (traced γ K t).Nonempty :=
  ⟨_,mem_image_of_mem _ ⟨h.start,unitInterval.nonneg _⟩⟩

omit [MetricSpace α] in
theorem traced_mono (γ : J → α) (K : Set J) : Monotone (traced γ K) :=
  fun _ _ hab => image_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hab))

theorem Retained.dist_cont (h : Retained γ K) (hc : Continuous γ) (p : α) :
    ContinuousOn (fun t => infDist p (traced γ K t)) K := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) (ε/2) (by positivity)
  have he (x y : J) (hx : x ∈ K) (hxy : x ≤ y) (hd : dist y x < δ) :
      dist (infDist p (traced γ K y)) (infDist p (traced γ K x)) < ε := by
    have hm := infDist_le_infDist_of_subset (x := p) (traced_mono γ K hxy) (h.nonempty x)
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hm)]
    suffices infDist p (traced γ K x) - ε/2 ≤ infDist p (traced γ K y) by linarith
    apply (le_infDist (h.nonempty y)).mpr
    rintro _ ⟨z,⟨hz,hzy⟩,rfl⟩
    rcases le_total z x with hl|hl
    · exact (sub_le_self _ (by positivity)).trans (infDist_le_dist_of_mem ⟨z,⟨hz,hl⟩,rfl⟩)
    have hzx : dist z x < δ := by
      change dist z.val x.val < δ
      change dist y.val x.val < δ at hd
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show x.val ≤ y.val from hxy))] at hd
      exact (Real.dist_le_of_mem_Icc (show z.val ∈ Icc x.val y.val from ⟨hl,hzy⟩)
        (left_mem_Icc.mpr hxy)).trans_lt hd
    have hh := infDist_le_dist_of_mem (x := p)
      (show γ x ∈ traced γ K x from ⟨x,⟨hx,le_rfl⟩,rfl⟩)
    linarith [hu hzx,dist_triangle p (γ z) (γ x)]
  refine ⟨δ,hδ,?_⟩
  intro y hy hd
  rcases le_total t y with hl|hl
  · exact he t y ht hl hd
  rw [dist_comm] at hd ⊢
  exact he y t hy hl hd


/-- Weighted distances to a dense set give a scalar clock which
strictly increases whenever a new point is added to the trace. -/
theorem Retained.clock [TopologicalSpace.SeparableSpace α] (h : Retained γ K)
    (hc : Continuous γ) :
    ∃ g : J → ℝ, ContinuousOn g K ∧ MonotoneOn g K ∧
      ∀ a ∈ K, ∀ b ∈ K, g a = g b ↔ traced γ K a = traced γ K b := by
  let _ : Nonempty α := ⟨γ 0⟩
  let p := TopologicalSpace.denseSeq α
  let v (i : ℕ) (t : J) := (1 / 2 : ℝ)^i * (1 - min 1 (infDist (p i) (traced γ K t)))
  have hn (i : ℕ) (t : J) : 0 ≤ v i t :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (min_le_left _ _))
  have hb (i : ℕ) (t : J) : v i t ≤ (1/2 : ℝ)^i :=
    mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (le_min zero_le_one infDist_nonneg))
  have hs (t : J) : Summable (fun i => v i t) :=
    summable_geometric_two.of_nonneg_of_le (fun i => hn i t) (fun i => hb i t)
  have hm (a b : J) (hab : a ≤ b) (i : ℕ) : v i a ≤ v i b :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_min_left _
      (infDist_le_infDist_of_subset (traced_mono γ K hab) (h.nonempty a))) _) (by positivity)
  let g (t : J) := ∑' i, v i t
  refine ⟨g,continuousOn_tsum (fun i => continuousOn_const.mul
    (continuousOn_const.sub (continuousOn_const.inf (h.dist_cont hc (p i)))))
    summable_geometric_two (fun i t _ => by rw [Real.norm_of_nonneg (hn i t)]; exact hb i t),
    fun a _ b _ hab => (hs a).tsum_le_tsum (hm a b hab) (hs b),?_⟩
  have hh (a b : J) (hab : a ≤ b) (he : g a = g b) : traced γ K a = traced γ K b := by
    refine Subset.antisymm (traced_mono γ K hab) ?_
    intro z hz
    by_contra hx
    have hcl : IsClosed (traced γ K a) :=
      (((h.closed.inter isClosed_Iic).isCompact).image hc).isClosed
    have hp := (hcl.notMem_iff_infDist_pos (h.nonempty a)).mp hx
    obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq α).exists_mem_open
      (isOpen_lt (continuous_const.min (continuous_infDist_pt (traced γ K b)))
        (continuous_const.min (continuous_infDist_pt (traced γ K a))))
      ⟨z,show min 1 (infDist z (traced γ K b)) < min 1 (infDist z (traced γ K a)) by
        rw [infDist_zero_of_mem hz,min_eq_right zero_le_one]; exact lt_min zero_lt_one hp⟩
    exact he.not_lt ((hs a).tsum_lt_tsum (hm a b hab)
      (i := i) (mul_lt_mul_of_pos_left (sub_lt_sub_left hi _) (by positivity)) (hs b))
  intro a _ b _
  constructor
  · intro he
    rcases le_total a b with hl|hl
    · exact hh a b hl he
    exact (hh b a hl he.symm).symm
  · intro he; simp only [g,v,he]

end LeanLibrary.EscapePaths
