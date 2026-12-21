module

public import LeanLibrary.ComplexDynamics.PrimaryRayTails.Result

/-! Recover a single physical clock across all glued passages. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightClock

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

/-- Orbit matching forces a dyadic time ratio. The orbit indices can
vary arbitrarily with both the height and the parameter. -/
theorem dyadic (g : Frame n l m M C δ Y G v h ρ K D R)
    (hu : u ∈ ball (-1:ℂ) ρ) (ht : t ∈ interval n h)
    (hc : crosses G u (input n m M C δ Y u) (output n m C δ Y v u t) k) :
    ∃ i j : ℕ, 2^i * parameterHeight (plane n u) = 2^j * t := by
  have ha := g.x _ hu
  have hb := g.y _ hu _ ht
  have hh := abs_le.mp ((abs_re_le_norm _).trans ha.2.1)
  have he := (re_le_norm _).trans hb.2.1
  obtain ⟨hl,_⟩ := arrive g.data (ball_subset_ball g.fits hu)
    (by linarith [g.room,g.positive,g.norm]) g.positive ha.1 hb.1 hc
    (by linarith [g.room,g.positive])
  obtain ⟨i,j,hij⟩ := (critical_link hl).power
  unfold goal at hij
  rw [upper_height g.angle.1 ((g.free _ hu).trans_le ht.1)] at hij
  exact ⟨i,j,hij⟩

theorem constant_ratio {f : ℝ → ℝ} (hh : 0 < h) (hf : ContinuousOn f (interval n h))
    (hr : ∀ s ∈ interval n h, ∃ i j : ℕ, 2^i * f s = 2^j * s)
    (ht : t ∈ interval n h) : f t * h = f h * t := by
  let A := Set.range (fun p : ℕ × ℕ => (2:ℝ)^p.1 / 2^p.2)
  let F (s : ℝ) := f s / s
  have hc : ContinuousOn F (interval n h) :=
    hf.div continuousOn_id (fun _ hs => (hh.trans_le hs.1).ne')
  have hd : Dense Aᶜ := (countable_range _).dense_compl ℝ
  have hi (s : ℝ) (hs : s ∈ interval n h) : F s ∈ A := by
    obtain ⟨i,j,hij⟩ := hr _ hs
    exact ⟨(j,i),(div_eq_div_iff (by positivity) (hh.trans_le hs.1).ne').mpr
      (hij.symm.trans (mul_comm _ _))⟩
  have hl (s t : ℝ) (hs : s ∈ interval n h) (ht : t ∈ interval n h) : F s ≤ F t := by
    by_contra! hlt
    obtain ⟨a,hn,ha⟩ := hd.exists_between hlt
    obtain ⟨b,hb,rfl⟩ := isPreconnected_Icc.intermediate_value ht hs hc (Ioo_subset_Icc_self ha)
    exact hn (hi b hb)
  have hx : h ∈ interval n h := left_mem_Icc.mpr (order n hh)
  exact (div_eq_div_iff (hh.trans_le ht.1).ne' hh.ne').mp
    (le_antisymm (hl t h ht hx) (hl h t hx ht))

/-- The factor on an arbitrary number of windows is exactly 2^(r q).
All time losses are confined to the first window. -/
theorem law {f : ℕ → ℝ → ℝ} (hh : 0 < h)
    (hf : ∀ k ≥ N, ContinuousOn (f k) (interval n h))
    (hr : ∀ k ≥ N, ∀ s ∈ interval n h, ∃ i j : ℕ, 2^i * f k s = 2^j * s)
    (he : ∀ k ≥ N, f k h = f (k+1) (2^(n+1)*h))
    (r : ℕ) (ht : t ∈ interval n h) :
    2^(r*(n+1)) * f (N+r) t * h = f N h * t := by
  have hl : ∀ k ≥ N, 2^(n+1)*f (k+1) h = f k h := by
    intro k hk
    have hg := constant_ratio hh (hf (k+1) (by omega)) (hr (k+1) (by omega))
      (right_mem_Icc.mpr (order n hh))
    rw [← he k hk] at hg
    apply mul_right_cancel₀ hh.ne'
    linarith
  have hg : 2^(r*(n+1))*f (N+r) h = f N h := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul,pow_add,mul_assoc,← Nat.add_assoc,hl _ (by omega),ih]
  rw [mul_assoc,constant_ratio hh (hf _ (by omega)) (hr _ (by omega)) ht,← mul_assoc,hg]

end LeanLibrary.FlightClock
