module

public import LeanLibrary.ComplexDynamics.FirstBadScale.Defs

public section

namespace LeanLibrary.FirstBadScale

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding

theorem failure_interval {g : ℂ → ℂ} {ε T : ℝ} {n : ℕ} (ht : 0 < T)
    (hg : goodRange g (T/2^n) T ε) (hb : ¬ goodRange g (T/2^(n+1)) T ε) :
    ∃ u t s, FirstArc g ε T u t s := by
  -- BEGIN PROOF
  unfold goodRange at hb
  push Not at hb
  obtain ⟨u, hu, t, s, hts, hle, hT, hbad⟩ := hb
  have ht' : 0 < t := (show 0 < T / (2 : ℝ)^(n + 1) by positivity).trans_le hts
  have hg' : T / (2 : ℝ)^n ≤ 2 * t := by
    rw [pow_succ, div_mul_eq_div_div] at hts
    simpa only [mul_comm t] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hts
  refine ⟨u, t, s, hu, ht', hle, hT, hbad, ?_⟩
  intro v hv a b hab hab' hbT
  exact hg v hv a b (hg'.trans hab) hab' hbT
  -- END PROOF

end LeanLibrary.FirstBadScale
