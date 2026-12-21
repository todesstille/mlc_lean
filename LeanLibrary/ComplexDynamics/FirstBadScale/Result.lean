module

public import LeanLibrary.ComplexDynamics.FirstBadScale.Fail
public import LeanLibrary.ComplexDynamics.FirstBadScale.Dyadic
public import LeanLibrary.ComplexDynamics.FirstBadScale.First
public import LeanLibrary.ComplexDynamics.FirstBadScale.Interval
public import LeanLibrary.ComplexDynamics.FirstBadScale.Clip
public import LeanLibrary.ComplexDynamics.FirstBadScale.ClipRatio

public section
noncomputable section

namespace LeanLibrary.FirstBadScale

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DynamicalRays LeanLibrary.RayTailContraction LeanLibrary.SeparatedLanding

variable {g : ℂ → ℂ} {ε T : ℝ}

theorem first_arc (ht : 0 < T) (h : ¬ smallTail g T ε) :
    ∃ u t s, FirstArc g ε T u t s := by
  obtain ⟨n,hg,hb⟩ := first_failure (dyadic_failure ht h)
  exact failure_interval ht hg hb

theorem bad_sequence (h : ¬ uniformTails g) {η : ℝ} (hη : 0 < η) :
    ∃ (ε : ℝ) (T : ℕ → ℝ) (u : ℕ → ℂ) (t s : ℕ → ℝ),
      0 < ε ∧ ε < η ∧ Tendsto T atTop (𝓝 0) ∧ ∀ i, FirstArc g ε (T i) (u i) (t i) (s i) := by
  obtain ⟨δ,hd,hl,hf⟩ := tail_failure h hη
  let R := fun n : ℕ => 1/((n:ℝ)+1)
  have he : ∀ i : ℕ, ∃ u t s, FirstArc g δ (R i) u t s := by
    intro i
    have hr : 0 < R i := by unfold R; positivity
    exact first_arc hr (hf _ hr)
  choose u t s hs using he
  exact ⟨δ,R,u,t,s,hd,hl,tendsto_one_div_add_atTop_nhds_zero_nat,hs⟩

end LeanLibrary.FirstBadScale
