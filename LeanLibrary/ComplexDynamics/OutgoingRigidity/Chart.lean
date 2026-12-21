module

public import LeanLibrary.ComplexDynamics.OutgoingRigidity.Read

/-! OutgoingRigidity — Chart. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OutgoingRigidity

open Complex Function Set Filter Metric Topology
open LeanLibrary.CriticalTransit LeanLibrary.AbelDistortion LeanLibrary.SchlichtReciprocal
open LeanLibrary.UpperHornAnchor

variable {z w a s v b t x y : ℂ} {D P B C R ε ρ r H K : ℝ} {h f g U V : ℂ → ℂ}
variable {n l : ℕ} {u : ℕ → ℂ} {F G : ℕ → ℂ → ℂ}

def outlet (C : ℝ) : Set ℂ := {z | z.re < C}

theorem outlet_open (C : ℝ) : IsOpen (outlet C) := isOpen_lt continuous_re continuous_const

theorem outlet_connected (C : ℝ) : IsPreconnected (outlet C) :=
  (convex_halfSpace_re_lt C).isPreconnected

structure Chart (f : ℂ → ℂ) (C : ℝ) : Prop where
  regular : AnalyticOnNhd ℂ f (outlet C)
  injective : InjOn f (outlet C)

theorem Chart.disks (d : Chart f C) (x : ℂ) :
    ∀ᶠ n : ℕ in atTop, Disk f (x-n) ((n:ℝ)/2) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (max 0 (2*(x.re-C))))] with n hn
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hn
  have he : ball (x-(n:ℂ)) ((n:ℝ)/2) ⊆ outlet C := by
    intro z hz
    have hh := (abs_re_le_norm _).trans_lt (mem_ball_iff_norm.mp hz)
    rw [sub_re,sub_re,natCast_re] at hh
    exact show z.re < C by linarith [(abs_lt.mp hh).2]
  exact ⟨half_pos hl,d.regular.mono he,d.injective.mono he⟩

/-- A relative translation is observable from a pair separated by one unit. -/
theorem Chart.recover (d : Chart f C) (x y : ℂ) :
    Tendsto (fun n : ℕ => (f (y-n)-f (x-n)) / (f (x+1-n)-f (x-n))) atTop (𝓝 (y-x)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  apply (reading (F := fun _ => f) (u := fun n => x-n) ht (d.disks x) (y-x)).congr'
  filter_upwards with n
  unfold quotient
  rw [show x-(n:ℂ)+(y-x) = y-n by ring,show x-(n:ℂ)+1 = x+1-n by ring]

def identifies (f g : ℂ → ℂ) (x y : ℂ) :=
  ∀ᶠ n : ℕ in atTop, f (x-n) = g (y-n)

theorem Chart.difference {x' y' : ℂ} (d : Chart f C) (e : Chart g B)
    (hx : identifies f g x x') (hu : identifies f g (x+1) (x'+1))
    (hy : identifies f g y y') : y-x = y'-x' := by
  apply tendsto_nhds_unique (d.recover x y)
  apply (e.recover x' y').congr'
  unfold identifies at *
  filter_upwards [hx,hu,hy] with n hn hm hk
  rw [hn,hm,hk]

def follows (h : ℂ → ℂ) (A : Set ℂ) (n : ℕ) (x y : ℂ) : Prop :=
  h^[n] x = y ∧ ∀ i ≤ n, h^[i] x ∈ A

theorem follows.unique {A : Set ℂ} (p : follows h A n x z)
    (q : follows h A n y z) (hi : InjOn h A) : x = y := by
  induction n generalizing z with
  | zero => exact p.1.trans q.1.symm
  | succ n ih =>
    have he := hi (p.2 n (by omega)) (q.2 n (by omega))
      (by rw [← iterate_succ_apply' h n,← iterate_succ_apply' h n,p.1,q.1])
    exact ih ⟨rfl,fun _ hb => p.2 _ (by omega)⟩ ⟨he.symm,fun _ hb => q.2 _ (by omega)⟩

end LeanLibrary.OutgoingRigidity
