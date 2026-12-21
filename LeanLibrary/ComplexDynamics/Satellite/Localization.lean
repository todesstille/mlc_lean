module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem localize_roots {f : Family} {q : ℕ} {c : ℂ} {R : ℝ}
    (hw : Window f q c R) {P : ℂ × ℂ → Prop}
    (hp : ∀ᶠ p in 𝓝 ((0, c) : ℂ × ℂ), P p) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ z ∈ closedBall c R, (f t)^[q] z = z → P (t, z) := by
  -- BEGIN PROOF
  refine (isCompact_closedBall c R).eventually_forall_of_forall_eventually ?_
  intro z hz
  by_cases hzc : z = c
  · subst z
    exact hp.mono fun _ hP _ => hP
  · have hcont : ContinuousAt (fun p : ℂ × ℂ => p.2 - step f q p) (0, z) :=
      continuous_snd.continuousAt.sub (hw.regular q le_rfl z hz).continuousAt
    have hne : z - step f q (0, z) ≠ 0 :=
      fun hzero => hzc (hw.only z hz hzero)
    exact (hcont.eventually_ne hne).mono fun p hno hroot =>
      False.elim (hno (sub_eq_zero.mpr hroot.symm))
  -- END PROOF

end LeanLibrary.Satellite
