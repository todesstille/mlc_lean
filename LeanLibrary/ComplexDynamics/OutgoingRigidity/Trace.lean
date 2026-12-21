module

public import LeanLibrary.ComplexDynamics.OutgoingRigidity.Chart

public import Mathlib.Topology.Compactness.CountablyCompact

/-! OutgoingRigidity — Trace. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingRigidity

open Complex Function Set Filter Metric Topology
open LeanLibrary.CriticalTransit LeanLibrary.AbelDistortion LeanLibrary.SchlichtReciprocal
open LeanLibrary.UpperHornAnchor

variable {z w a s v b t x y : ℂ} {D P B C R ε ρ r H K : ℝ} {h f g U V : ℂ → ℂ}
variable {n l : ℕ} {u : ℕ → ℂ} {F G : ℕ → ℂ → ℂ}

def sectionAt (H : ℝ) : Set ℂ := {w | 1 < w.re ∧ w.re < 2 ∧ H < w.im}

def limitError (K H : ℝ) (w : ℂ) := K * Real.exp (-2*Real.pi*(w.im-H))

/-- The incoming values are shared. There is no continuity assumption on the
chosen limit entry, even within a fundamental strip. -/
structure Trace (f U h : ℂ → ℂ) (A : Set ℂ) (C H K : ℝ) (m : ℕ) (g : ℂ → ℂ) : Prop
    extends Chart f C where
  decay : ∀ w ∈ sectionAt H, ‖g w - w‖ ≤ limitError K H w
  returns : ∀ w ∈ sectionAt H, ∀ n : ℕ, m ≤ n → follows h A n (f (g w-n)) (U w)

variable {A : Set ℂ} {m : ℕ} {S T : ℂ → ℂ}

theorem identifies.next (e : identifies f g x y) : identifies f g (x+1) (y+1) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp e
  apply eventually_atTop.mpr
  refine ⟨n+1,?_⟩
  rintro (_|k) hk
  · omega
  push_cast
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,hn k (by omega)]

theorem Trace.identify (d : Trace f U h A C H K m S) (e : Trace g U h A C H K m T)
    (hi : InjOn h A) (hw : w ∈ sectionAt H) : identifies f g (S w) (T w) := by
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (d.returns _ hw n hn).unique (e.returns _ hw n hn) hi

def ray (H : ℝ) (n : ℕ) := (3/2:ℂ) + ((H+1+n:ℝ):ℂ)*I

theorem on_ray (H : ℝ) (n : ℕ) : ray H n ∈ sectionAt H := by
  simp [ray,sectionAt]
  constructor <;> norm_num
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem Trace.ray_limit (d : Trace f U h A C H K m S) :
    Tendsto (fun n => S (ray H n) - ray H n) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => 1+(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n:ℝ) ≤ 1+n) tendsto_natCast_atTop_atTop
  have ht := (Real.tendsto_exp_atBot.comp
    (hu.const_mul_atTop_of_neg
      (show -2 * Real.pi < 0 by linarith [Real.pi_pos]))).const_mul K
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards with n
  have hc := d.decay _ (on_ray H n)
  simpa [limitError,ray,Function.comp_def,add_assoc] using hc

theorem Trace.same_entry (d : Trace f U h A C H K m S) (e : Trace g U h A C H K m T)
    (hi : InjOn h A) : EqOn S T (sectionAt H) := by
  intro w hw
  have hx := d.identify e hi hw
  have ht := d.ray_limit.sub e.ray_limit
  rw [sub_zero] at ht
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ)))
  apply ht.congr'
  filter_upwards with n
  have he := d.toChart.difference e.toChart hx hx.next (d.identify e hi (on_ray H n))
  linear_combination he

end LeanLibrary.OutgoingRigidity
