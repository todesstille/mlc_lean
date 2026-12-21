module

public import LeanLibrary.ComplexDynamics.EscapePaths.Repetition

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

open TauCeti

def tick (x : ℝ) : J := projIcc 0 1 zero_le_one (Int.fract x)
def lap (n : ℕ) (t : J) := tick (n * t.val)

theorem tick_coe (x : ℝ) : (tick x).val = Int.fract x := by
  let t : J := ⟨Int.fract x,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  exact congrArg Subtype.val (projIcc_val zero_le_one t)

@[simp] theorem lap_start (n : ℕ) : lap n 0 = 0 := by
  apply Subtype.ext; simp [lap,tick_coe]
@[simp] theorem lap_end (n : ℕ) : lap n 1 = 0 := by
  apply Subtype.ext; simp [lap,tick_coe]

theorem tick_cont {A : Type} [TopologicalSpace A] {f : A → J → ℂ}
    (hc : Continuous (uncurry f)) (he : ∀ a, f a 0 = f a 1) :
    Continuous (fun p : A × ℝ => f p.1 (tick p.2)) := by
  let g (a : A) (x : ℝ) := f a (projIcc 0 1 zero_le_one x)
  have hg : Continuous (uncurry g) :=
    hc.comp (continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))
  exact hg.continuousOn.comp_fract' (f := g) (fun a => by
    simpa [g] using he a)

def wind (b : J → ℂ) (n : ℕ) (t : J) := b (lap n t) - timePoint (lap n t) + n * timePoint t

@[simp] theorem wind_zero (b : J → ℂ) (n : ℕ) : wind b n 0 = b 0 := by simp [wind,timePoint]
@[simp] theorem wind_end (b : J → ℂ) (n : ℕ) : wind b n 1 = b 0 + n := by simp [wind,timePoint]

theorem wind_target (b : J → ℂ) (n : ℕ) (t : J) : target (wind b n t) = target (b (lap n t)) := by
  have he : wind b n t = b (lap n t) + (⌊n*t.val⌋:ℤ) := by
    have H := congrArg (fun x : ℝ => (x:ℂ)) (Int.self_sub_fract (n*t.val))
    simp only [wind,lap,timePoint,tick_coe]
    push_cast at H
    linear_combination H
  rw [he,target_shift]

theorem wind_cont (hb : Continuous b) (he : b 1 = b 0+1) (n : ℕ) : Continuous (wind b n) := by
  have hp := tick_cont (f := fun (_ : Unit) t => b t - timePoint t)
    ((hb.sub timePoint_cont).comp continuous_snd) (by intro a; simp [he,timePoint])
  have hc : Continuous (fun t : J => ((),(n:ℝ)*t.val)) :=
    continuous_const.prodMk (continuous_const.mul continuous_subtype_val)
  exact (hp.comp hc).add (continuous_const.mul timePoint_cont)

end LeanLibrary.EscapePaths
