module

public import LeanLibrary.ComplexDynamics.EscapePaths.Tube

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

variable {γ : ℝ → ℂ} {b : ℝ} {x : ℕ → ℂ} {l : Filter ℝ}

/-- Trim a path at its first meeting with a sphere. -/
theorem sphere_contact (hu : u ∈ ball a r) (hs : IsPathConnected S) (hx : u ∈ S)
    (hn : ¬ S ⊆ ball a r) :
    ∃ T ⊆ S, IsConnected T ∧ u ∈ T ∧ T ⊆ closedBall a r ∧ ∃ v ∈ T, dist v a = r := by
  obtain ⟨w,hw,hw'⟩ := not_subset.mp hn
  have hj := hs.joinedIn _ hx _ hw
  let f := hj.somePath.extend
  have h0 : f 0 = u := hj.somePath.extend_zero
  have h1 : f 1 = w := hj.somePath.extend_one
  let q (t : ℝ) := dist (f t) a
  have hq : Continuous q := f.continuous.dist continuous_const
  have hl : q 0 < r := by unfold q; rw [h0]; exact hu
  have hr : r ≤ q 1 := by unfold q; rw [h1]; exact not_lt.mp hw'
  have hex : (Icc 0 1 ∩ q ⁻¹' {r}).Nonempty := by
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hq.continuousOn ⟨hl.le,hr⟩
    exact ⟨t,ht,he⟩
  have hc : IsClosed (Icc 0 1 ∩ q ⁻¹' {r}) := isClosed_Icc.inter (isClosed_singleton.preimage hq)
  obtain ⟨hb,hle⟩ := hc.isLeast_csInf hex ⟨0,fun _ h => h.1.1⟩
  let c := sInf (Icc 0 1 ∩ q ⁻¹' {r})
  have he : q c = r := hb.2
  have hsub : Icc 0 c ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hb.1.2
  refine ⟨f '' Icc 0 c,?_,(isConnected_Icc hb.1.1).image _ f.continuous.continuousOn,
    ⟨0,left_mem_Icc.mpr hb.1.1,h0⟩,?_,_,mem_image_of_mem f (right_mem_Icc.mpr hb.1.1),he⟩
  · rintro _ ⟨t,ht,rfl⟩
    unfold f
    rw [hj.somePath.extend_apply (hsub ht)]
    exact hj.somePath_mem _
  · rintro _ ⟨t,ht,rfl⟩
    change q t ≤ r
    by_contra! h
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc ht.1 hq.continuousOn ⟨hl.le,h.le⟩
    have hu : c ≤ z := hle ⟨hsub ⟨hz.1,hz.2.trans ht.2⟩,hz'⟩
    exact h.ne (he ▸ congrArg q (ht.2.antisymm (hu.trans hz.2)).symm)

/-- Uniform separation from the center value on each sufficiently small circle. -/
theorem Exit.separation (e : Exit F D i v) (s : Sheet F D) :
    ∃ R > 0, ∀ r > 0, r ≤ R → ∃ η > 0, ∀ w, dist w v = r →
      η ≤ dist (mark F i w) (mark F i v) := by
  have hd := (s.analytic e.before le_rfl).hasStrictDerivAt
  have hn := e.simple s
  obtain ⟨R,hR,hh⟩ := Metric.eventually_nhds_iff_ball.mp (hd.eventually_left_inverse hn)
  have hc := (hd.to_localInverse hn).hasDerivAt.continuousAt
  refine ⟨R/2,half_pos hR,?_⟩
  intro r hr hr'
  obtain ⟨η,hη,hg⟩ := Metric.continuousAt_iff.mp hc r hr
  refine ⟨η,hη,fun w hw => le_of_not_gt fun he => ?_⟩
  have H := hg he
  rw [hh w (mem_ball.mpr (hw.trans_lt (hr'.trans_lt (half_lt_self hR)))),
    hh v (mem_ball_self hR),hw] at H
  exact lt_irrefl _ H

end LeanLibrary.EscapePaths
