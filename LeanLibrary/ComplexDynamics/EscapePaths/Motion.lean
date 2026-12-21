module

public import LeanLibrary.ComplexDynamics.EscapePaths.Orbit

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.HornCovering

variable {F : ℂ → ℂ} {D : Set ℂ} {k i j : ℕ} {u v : ℂ} {r : ℝ}

/-- The last mark stays fixed. All earlier marks move inside the same bounded domain. -/
structure Motion (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) (v : ℂ) (r : ℝ) (Z : ℕ → ℂ → ℂ) : Prop where
  center : ∀ i ≤ k, Z i v = mark F i v
  hol : ∀ i ≤ k, AnalyticOnNhd ℂ (Z i) (ball v r)
  inside : ∀ i < k, MapsTo (Z i) (ball v r) D
  last : ∀ u, Z k u = mark F k v
  nz : ∀ u ∈ ball v r, ∀ i ≤ k, Z i u ≠ 0
  sep : ∀ u ∈ ball v r, ∀ i j, i < j → j ≤ k → Z i u ≠ Z j u

def seed (F : ℂ → ℂ) (k : ℕ) (v : ℂ) (i : ℕ) : ℂ → ℂ :=
  if i < k then mark F i else fun _ => mark F k v

theorem Exit.seed_disk (h : Exit F D k v) (s : Sheet F D) :
    ∃ r > 0, Motion F D k v r (seed F k v) := by
  let Z := seed F k v
  have hc : ∀ i ≤ k, Z i v = mark F i v := by
    intro i hi
    rcases hi.eq_or_lt with rfl | he <;> simp [Z,seed, *]
  have ha (i : ℕ) (hi : i ≤ k) : AnalyticAt ℂ (Z i) v := by
    by_cases he : i < k
    · simpa [Z,seed,he] using
        (s.analytic h.before hi)
    · simp [Z,seed,he,analyticAt_const]
  have hn : ∀ᶠ u in 𝓝 v, ∀ i ∈ Iic k, Z i u ≠ 0 :=
    (eventually_all_finite (finite_Iic k)).mpr fun i hi =>
      (ha i hi).continuousAt.eventually (eventually_ne_nhds (by rw [hc i hi]; exact h.nz s hi))
  have hs : ∀ᶠ u in 𝓝 v, ∀ j ∈ Iic k, ∀ i ∈ Iio j, Z i u ≠ Z j u := by
    refine (eventually_all_finite (finite_Iic k)).mpr fun j hj =>
      (eventually_all_finite (finite_Iio j)).mpr fun i hi => ?_
    have hle : i ≤ k := le_trans (le_of_lt hi) hj
    exact ((ha i hle).continuousAt.sub (ha j hj).continuousAt).eventually
      (eventually_ne_nhds (by rw [Pi.sub_apply,hc i hle,hc j hj]; exact sub_ne_zero.mpr (h.ne hi hj)))
      |>.mono fun _ hz => sub_ne_zero.mp hz
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp
    ((s.active_open k).eventually_mem h.before |>.and (hn.and hs))
  refine ⟨r,hr,hc,?_,?_,fun u => by simp [seed],fun u hu => (hb u hu).2.1,
    fun u hu i j hi hj => (hb u hu).2.2 j hj i hi⟩
  · intro i hi u hu
    by_cases he : i < k
    · simp only [seed,he,ite_true]
      exact s.analytic (hb u hu).1 hi
    · simp [seed,he,analyticAt_const]
  · intro i hi u hu
    simpa [seed,hi] using (show Active F D k u from (hb u hu).1) i hi

variable {Z : ℕ → ℂ → ℂ}

theorem Motion.lift_one (h : Motion F D k v r Z) (s : Sheet F D) (hr : 0 < r)
    (hi : i < k) :
    ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X (ball v r) ∧ X v = mark F i v ∧
      MapsTo X (ball v r) D ∧ ∀ u ∈ ball v r, F (X u) = Z (i+1) u / Z 0 u := by
  let g (u : ℂ) := Z (i+1) u / Z 0 u
  have hg : AnalyticOnNhd ℂ g (ball v r) := fun u hu =>
    (h.hol (i+1) hi u hu).div (h.hol 0 (Nat.zero_le k) u hu) (h.nz u hu 0 (Nat.zero_le k))
  have hm : MapsTo g (ball v r) regular_values := by
    intro u hu
    have hn := h.nz u hu 0 (Nat.zero_le k)
    exact ⟨div_ne_zero (h.nz u hu (i+1) hi) hn,
      fun he => h.sep u hu 0 (i+1) (Nat.zero_lt_succ i) hi ((div_eq_one_iff_eq hn).mp he).symm⟩
  have hv := mem_ball_self (x := v) hr
  have hd := h.inside i hi hv
  rw [h.center _ hi.le] at hd
  have he : D.indicator F (mark F i v) = g v := by
    unfold g
    rw [indicator_of_mem hd, h.center _ hi, advance,eq_div_iff (h.nz _ hv 0 (Nat.zero_le k)),
      h.center 0 (Nat.zero_le k),initial,mul_comm]
  obtain ⟨X,hX,hv',hm',he'⟩ := lift_convex isOpen_ball (convex_ball v r)
    s.cover s.cover_analytic hg hm hv he
  refine ⟨X,hX,hv',fun _ hu => s.on_cover (hm' hu),fun u hu => ?_⟩
  exact (indicator_of_mem (s.on_cover (hm' hu)) F).symm.trans (he' _ hu)

end LeanLibrary.EscapePaths
