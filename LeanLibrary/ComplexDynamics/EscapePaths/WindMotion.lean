module

public import LeanLibrary.ComplexDynamics.EscapePaths.TargetMotion

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}

theorem TargetMotion.laps (h : TargetMotion E (target ∘ b) W)
    (he : Meets W W 0 1) (n : ℕ) :
    TargetMotion E (repeatTarget b n) (EscapePaths.laps W n) := by
  have hh (t : J) : repeatTarget b n t = (target ∘ b) (lap n t) := wind_target _ _ _
  constructor
  · have hc := tick_cont (f := fun (_ : Unit) t => (target ∘ b) t)
      (h.cont.comp continuous_snd) (by
        intro u
        have hK := isCompact_singleton (x := (0:ℂ))
        have ht (t : J) : Tendsto (fun n => W n t 0) atTop (𝓝 ((target ∘ b) t)) :=
          (h.limit _ hK).tendsto_at (show (t,(0:ℂ)) ∈ univ ×ˢ ({0} : Set ℂ)
            from ⟨mem_univ _,rfl⟩)
        exact tendsto_nhds_unique_of_eventuallyEq (ht 0) (ht 1)
          ((he _ hK).mono fun _ hn => hn (mem_singleton _)))
    rw [show repeatTarget b n = _ from funext hh]
    exact hc.comp (show Continuous (fun t : J => ((),(n:ℝ)*t.val)) from
      continuous_const.prodMk (continuous_const.mul continuous_subtype_val))
  · exact fun K hk => (h.hol _ hk).mono fun _ hn t => hn _
  · intro K hk
    filter_upwards [h.joint _ hk,he _ hk] with i hi h₁ using laps_joint hi h₁ n
  · intro K hk
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.limit _ hk) ε hε] with i hi p hp
    rw [comp_apply,hh]; exact hi (lap n p.1,p.2) ⟨mem_univ _,hp.2⟩
  · exact fun K hk => (h.out _ hk).mono fun _ hn t => hn _

@[simp] theorem laps_zero (W : ℕ → J → ℂ → ℂ) (i n : ℕ) :
    laps W n i 0 = W i 0 := by simp [laps]
@[simp] theorem laps_one (W : ℕ → J → ℂ → ℂ) (i n : ℕ) :
    laps W n i 1 = W i 0 := by simp [laps]

end LeanLibrary.EscapePaths
