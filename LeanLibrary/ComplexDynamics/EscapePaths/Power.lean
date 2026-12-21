module

public import LeanLibrary.ComplexDynamics.EscapePaths.Fill

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open Function.Periodic

/-- A unit disk, unramified or simply ramified above the marked point. -/
def Power (F : ℂ → ℂ) (D : Set ℂ) (g : ℂ → ℂ) : Prop :=
  Disk g 0 1 ∧ MapsTo g (ball 0 1) D ∧
    ∀ u ∈ ball (0:ℂ) 1, dist (F (g u)) 1 = ‖u‖ ∨ dist (F (g u)) 1 = ‖u‖^2

theorem Around.disk (h : Around F D g) (s : Sheet F D) (hc : CriticalEnd F D)
    (ht : ∀ a ∈ D, Two F a) (hu : u ∈ high 0) :
    ∃ G, Power F D G ∧ g u ∈ G '' ball 0 1 := by
  rcases h.periods s hc ht with hp|⟨hp,hn⟩
  · obtain ⟨G,hG,hD,h0,he⟩ := h.fill s hc (τ := 1) one_pos (by simpa)
    have hh (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : F (G w) = 1+w := by
      by_cases h' : w = 0
      · rw [h',h0,add_zero]
      obtain ⟨z,hz,rfl⟩ := q_preimage one_pos hw h'
      rw [he z hz,h.right z hz,q_one]
    refine ⟨G,⟨⟨one_pos,hG,?_⟩,hD,fun z hz => Or.inl (by rw [hh z hz]; simp [dist_eq_norm])⟩,
      _,q_small one_pos hu,he u hu⟩
    exact fun x hx y hy heq =>
      add_left_cancel ((hh _ hx).symm.trans ((congrArg F heq).trans (hh _ hy)))
  · obtain ⟨G,hG,hD,h0,he⟩ := h.fill s hc (τ := 2) (by norm_num) (by simpa)
    have hh (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : F (G w) = 1+w^2 := by
      by_cases hn : w = 0
      · simp [hn,h0]
      obtain ⟨z,hz,rfl⟩ := q_preimage (by norm_num : (0:ℝ) < 2) hw hn
      rw [he z hz,h.right z hz,q_sq]
    refine ⟨G,⟨⟨one_pos,hG,?_⟩,hD,fun z hz => Or.inr
      (by rw [hh z hz]; simp [dist_eq_norm])⟩,_,q_small (by norm_num : (0:ℝ) < 2) hu,he u hu⟩
    intro x hx y hy heq
    have H : x^2 = y^2 := add_left_cancel ((hh _ hx).symm.trans ((congrArg F heq).trans (hh _ hy)))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with h|h
    · exact h
    by_cases hz : y = 0
    · simp [h,hz]
    obtain ⟨z,hz',rfl⟩ := q_preimage (by norm_num : (0:ℝ) < 2) hy hz
    rw [h,← q_flip,he _ (show z+1 ∈ high 0 by simpa [high] using hz'),he z hz'] at heq
    exact (hn z hz' heq).elim

theorem Sheet.power_regular (s : Sheet F D) (hc : CriticalEnd F D)
    (ht : ∀ a ∈ D, Two F a) (hu : u ∈ D) (hd : F u ∈ ball (1:ℂ) 1)
    (hn : F u ≠ 1) : ∃ G, Power F D G ∧ u ∈ G '' ball 0 1 := by
  obtain ⟨z,hz,he⟩ := q_preimage one_pos
    (show F u - 1 ∈ ball (0:ℂ) 1 by simpa [mem_ball,dist_eq_norm] using hd) (sub_ne_zero.mpr hn)
  rw [q_one] at he
  have he' : D.indicator F u = 1 + turn z := by rw [indicator_of_mem hu,he]; ring
  obtain ⟨g,hg,h0,hm,hf⟩ := lift_convex (g := fun w => 1 + turn w)
    (high_open 0) (high_convex 0) s.cover s.cover_analytic
    (fun z _ => analyticAt_const.add (turn_jet.1 z (mem_univ _))) (fun _ hw => one_plus_regular hw)
    hz he'
  have ha : Around F D g := ⟨hg,fun _ h => s.on_cover (hm h),
    fun _ h => (indicator_of_mem (s.on_cover (hm h)) F).symm.trans (hf _ h)⟩
  rw [← h0]
  exact ha.disk s hc ht hz

end LeanLibrary.EscapePaths
