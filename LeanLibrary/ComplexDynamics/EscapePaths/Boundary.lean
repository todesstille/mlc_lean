module

public import LeanLibrary.ComplexDynamics.EscapePaths.Tail

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

variable {S A : Set ℂ} {v : ℂ}

/-- First contact along a path avoiding a countable exceptional set. -/
theorem first_contact (hs : IsOpen S) (hb : Bornology.IsBounded S) (hc : A.Countable)
    (hu : v ∈ S) (hv : v ∉ A) :
    ∃ (γ : ℝ → ℂ) (b : ℝ), Continuous γ ∧ γ b ∉ A ∧ γ b ∉ S ∧
      ∀ᶠ t in 𝓝[<] b, γ t ∈ S := by
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  have he : {z : ℂ | M < ‖z‖}.Nonempty := by
    obtain ⟨n,hn⟩ := exists_nat_gt M
    exact ⟨n,by simpa using hn⟩
  obtain ⟨w,hw,ha⟩ := (hc.dense_compl ℝ).inter_open_nonempty _
    (isOpen_lt continuous_const continuous_norm) he
  have hn : w ∉ S := fun h => not_lt_of_ge (hM w h) hw
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hj := (hc.isPathConnected_compl_of_one_lt_rank hrank).joinedIn v hv w ha
  let γ := hj.somePath.extend
  have h0 : γ 0 = v := hj.somePath.extend_zero
  have h1 : γ 1 = w := hj.somePath.extend_one
  let T := Icc (0:ℝ) 1 ∩ γ ⁻¹' Sᶜ
  have ht : (1:ℝ) ∈ T := ⟨right_mem_Icc.mpr zero_le_one,by simpa [h1] using hn⟩
  have hcl : IsClosed T := isClosed_Icc.inter (hs.isClosed_compl.preimage γ.continuous)
  obtain ⟨hbt,hl⟩ := hcl.isLeast_csInf ⟨1,ht⟩ ⟨0,fun _ h => h.1.1⟩
  let b := sInf T
  have hpos : 0 < b := lt_of_le_of_ne hbt.1.1 (by
    intro he
    exact hbt.2 (show γ b ∈ S by rw [← he,h0]; exact hu))
  have hA : γ b ∉ A := by
    unfold γ
    rw [hj.somePath.extend_apply hbt.1]
    exact hj.somePath_mem _
  refine ⟨γ,b,γ.continuous,hA,hbt.2,?_⟩
  filter_upwards [Ioo_mem_nhdsLT hpos] with t ht'
  by_contra hn'
  exact not_lt_of_ge (hl (show t ∈ T from
    ⟨⟨ht'.1.le,ht'.2.le.trans hbt.1.2⟩,hn'⟩)) ht'.2

end LeanLibrary.EscapePaths
