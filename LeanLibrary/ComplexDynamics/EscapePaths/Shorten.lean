module

public import LeanLibrary.ComplexDynamics.EscapePaths.Inverse

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

variable {L Y : ℂ → ℂ}

/-- The bounded-strip part of the end statement in §3.2, equation (6).
The exterior inverse is fixed before the limit and before the strip. -/
def Lands (Y : ℂ → ℂ) (c : ℂ) : Prop :=
  ∀ H : ℝ, ∀ ε > 0, ∃ A : ℝ, ∀ z : ℂ, A ≤ z.re → 1 ≤ z.im → z.im ≤ H →
    dist (Y z) c < ε

theorem Branch.track_hol (h : Branch F D k g r) (s : Sheet F D) (hl : AnalyticOnNhd ℂ L (high r))
    (he : ∀ z ∈ high r, target (L z) = g z) (hu : r+1 ≤ u.im)
    (hb : ∀ X, shifted L u X ∈ high 0) :
    ∃ Y, Inverse F D Y ∧ ∀ X : ℝ, mark F k (g (u+X)) = Y (shifted L u X) := by
  have hh : u ∈ high r := by change r < u.im; linarith
  let f (X : ℝ) := g (u+X)
  have hc : Continuous (fun X : ℝ => u+X) := continuous_const.add continuous_ofReal
  have hm (X : ℝ) : u+X ∈ high r := by simpa [high] using hh
  have hf : Continuous f := h.hol.continuousOn.comp_continuous hc hm
  have hZ : Continuous (shifted L u) :=
    hc.sub (hl.continuousOn.comp_continuous hc hm)
  have ha (X : ℝ) : mark F k (f X) ∈ D := (h.exit (hm X)).before _ (Nat.lt_succ_self _)
  have ht : Continuous (mark F k ∘ f) := continuous_iff_continuousAt.mpr fun X =>
    (s.analytic (h.exit (hm X)).before (Nat.le_succ k)).continuousAt.comp (f := f) hf.continuousAt
  obtain ⟨Y,hY,h0⟩ := s.inverse (hb 0) (ha 0) (h.reduced s he hh 0)
  have hcY := hY.hol.continuousOn.comp_continuous hZ hb
  have H := s.eqOn isPreconnected_univ ht.continuousOn hcY.continuousOn
    (fun X _ => ha X) (fun X _ => hY.inside (hb X))
    (fun X _ => by change F (mark F k (g (u+X))) ∈ regular_values; rw [h.reduced s he hh X]; exact regular_target (hb X) :
      MapsTo (F ∘ (mark F k ∘ f)) univ regular_values)
    (fun X _ => (h.reduced s he hh X).trans (hY.right _ (hb X)).symm) (mem_univ 0) h0.symm
  exact ⟨Y,hY,fun X => H (mem_univ X)⟩

theorem Branch.track (h : Branch F D k g r) (s : Sheet F D) (hl : Logarithm L r)
    (he : ∀ z ∈ high r, target (L z) = g z) (hu : r+1 ≤ u.im)
    (hb : ∀ X, shifted L u X ∈ high 0) :
    ∃ Y, Inverse F D Y ∧ ∀ X : ℝ, mark F k (g (u+X)) = Y (shifted L u X) :=
  h.track_hol s hl.hol he hu hb

/-- Equation (9): every additional turn is taken on the same inverse
sheet. At the limit one mark is removed and the new exit is simple. -/
theorem Sheet.shorten_uniform_of_inj (s : Sheet F D)
    (d : DisksAt F D 1) (hi : ∀ {r : ℝ} {k : ℕ} {g : ℂ → ℂ}, Branch F D k g r → InjOn g (high r))
    (hland : ∀ Y, Inverse F D Y → ∃ c ∉ D, Lands Y c) :
    ∀ r : ℝ, ∃ H ≥ r+1, ∀ {k g}, Branch F D k g r → ∀ u : ℂ, H ≤ u.im →
      ∃ (L Y : ℂ → ℂ) (c v : ℂ), Logarithm L r ∧ (∀ z ∈ high r, target (L z) = g z) ∧
        Inverse F D Y ∧ Lands Y c ∧ c ∉ D ∧
        (∀ X : ℝ, mark F k (g (u+X)) = Y (shifted L u X)) ∧
        Tendsto (fun X : ℝ => g (u+X)) atTop (𝓝 v) ∧ v ∈ Fiber F D c k ∧
        deriv (mark F k) v ≠ 0 := by
  obtain ⟨B,hB,hb⟩ := s.log_bound
  intro r
  refine ⟨max (r+1) (B+1),le_max_left _ _,?_⟩
  intro k g h u hu
  obtain ⟨h1,h2⟩ := max_le_iff.mp hu
  have hu' : u ∈ high r := by change r < u.im; linarith
  obtain ⟨L,hL,he⟩ := h.logarithm s hu'
  have hl := h.control_of_inj s (hi h) hL he
  have hm (X : ℝ) : u+X ∈ high r := by simpa [high] using hu'
  have hz (X : ℝ) : 1 ≤ (shifted L u X).im ∧ (shifted L u X).im ≤ u.im+B := by
    have H := abs_le.mp (hb k (L (u+X)) (by rw [he _ (hm X)]; exact h.exit (hm X)))
    simp only [shifted,sub_im,add_im,ofReal_im,add_zero]
    constructor <;> linarith
  obtain ⟨Y,hY,hX⟩ := h.track s hl he h1 (fun X => zero_lt_one.trans_le (hz X).1)
  obtain ⟨c,hc,hy⟩ := hland Y hY
  let f (X : ℝ) := g (u+X)
  have hf : Continuous f := h.hol.continuousOn.comp_continuous
    (continuous_const.add continuous_ofReal) hm
  have ht : Tendsto (mark F k ∘ f) atTop (𝓝 c) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨A,hA⟩ := hy (u.im+B) ε hε
    filter_upwards [(hl.right h1).eventually (eventually_ge_atTop A)] with X hx
    change dist (mark F k (g (u+X))) c < ε
    rw [hX X]
    exact hA _ hx (hz X).1 (hz X).2
  obtain ⟨v,hv,ht'⟩ := s.endpoint_top d hf
    (fun X i hi => (h.exit (hm X)).before _ (Nat.lt_succ_of_lt hi)) ht hc
  have hex : Exit F D k v := ⟨hv.1,by rw [hv.2]; exact hc⟩
  exact ⟨L,Y,c,v,hl,he,hY,hy,hc,hX,ht',hv,hex.simple s⟩

theorem Sheet.shorten_uniform (s : Sheet F D)
    (d : DisksAt F D 1) (hd : NoPuncture D)
    (hland : ∀ Y, Inverse F D Y → ∃ c ∉ D, Lands Y c) :
    ∀ r : ℝ, ∃ H ≥ r+1, ∀ {k g}, Branch F D k g r → ∀ u : ℂ, H ≤ u.im →
      ∃ (L Y : ℂ → ℂ) (c v : ℂ), Logarithm L r ∧ (∀ z ∈ high r, target (L z) = g z) ∧
        Inverse F D Y ∧ Lands Y c ∧ c ∉ D ∧
        (∀ X : ℝ, mark F k (g (u+X)) = Y (shifted L u X)) ∧
        Tendsto (fun X : ℝ => g (u+X)) atTop (𝓝 v) ∧ v ∈ Fiber F D c k ∧
        deriv (mark F k) v ≠ 0 :=
  s.shorten_uniform_of_inj d (fun h => h.univalent s hd) hland

theorem Branch.shorten (h : Branch F D k g r) (s : Sheet F D)
    (d : DisksAt F D 1) (hd : NoPuncture D)
    (hland : ∀ Y, Inverse F D Y → ∃ c ∉ D, Lands Y c) :
    ∃ H, ∀ u : ℂ, H ≤ u.im →
      ∃ (L Y : ℂ → ℂ) (c v : ℂ), Logarithm L r ∧ (∀ z ∈ high r, target (L z) = g z) ∧
        Inverse F D Y ∧ Lands Y c ∧ c ∉ D ∧
        (∀ X : ℝ, mark F k (g (u+X)) = Y (shifted L u X)) ∧
        Tendsto (fun X : ℝ => g (u+X)) atTop (𝓝 v) ∧ v ∈ Fiber F D c k ∧
        deriv (mark F k) v ≠ 0 := by
  obtain ⟨H,_,hH⟩ := s.shorten_uniform d hd hland r
  exact ⟨H,hH h⟩

end LeanLibrary.EscapePaths
