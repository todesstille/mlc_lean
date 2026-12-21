module

public import LeanLibrary.ComplexDynamics.FirstBadScale.Defs

public section

namespace LeanLibrary.FirstBadScale

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding

theorem dyadic_failure {g : ℂ → ℂ} {ε T : ℝ} (ht : 0 < T) (h : ¬ smallTail g T ε) :
    ∃ n : ℕ, ¬ goodRange g (T/2^n) T ε := by
  -- BEGIN PROOF
  unfold smallTail at h
  push_neg at h
  obtain ⟨u, hu, t, s, ht', hts, hs, hbad⟩ := h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / t) (by norm_num : (1 : ℝ) < 2)
  have hlow : T / (2 : ℝ)^n ≤ t := (div_le_iff₀ (by positivity)).mpr (by
    have hh := (div_lt_iff₀ ht').mp hn
    rw [mul_comm] at hh
    exact hh.le)
  exact ⟨n, fun hg => hbad.not_ge (hg u hu t s hlow hts hs)⟩
  -- END PROOF

end LeanLibrary.FirstBadScale
