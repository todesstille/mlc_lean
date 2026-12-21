module

public import LeanLibrary.ComplexDynamics.LiftPassage.Strip

/-! Ends of the full passage and holomorphic dependence in parameter disks. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftPassage

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable {N : ℕ} {ι : Type*} {l : Filter ι} {y : ι → ℂ}

theorem Passage.phase (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (hz : z ∈ wide N) (hu : 8*(|R|+3) ≤ |z.im|) :
    |(a*extended h a W N z).im-a.re*z.im| ≤ |a.re*z.im|/2+2 := by
  let i := index N z
  let w := z-(i:ℂ)
  have he : w.im = z.im := by simp [w]
  have hi := limit_index hn (index_le N z)
  have hw : w ∈ strip := slice_strip (index_in hz)
  have hm := p.control.start
  have ht := phase_estimate hm.angle hm.chart hm.slope hw (by rwa [he])
  rw [he] at ht
  have hd := displacement (p.chain hw hi).1
  have hb : ‖path h a W w i-W w‖ ≤ 2*(i:ℝ) := by
    have hc := norm_sub_norm_le (path h a W w i-W w) (i:ℂ)
    rw [norm_natCast] at hc
    change ‖path h a W w i-W w-i‖ ≤ (i:ℝ)/4 at hd
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hl := (abs_im_le_norm _).trans ((norm_mul_le a _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
  rw [mul_sub,sub_im] at hl
  have hc : ‖a‖*(2*(i:ℝ)) ≤ 2 := by
    have hu : (i:ℝ)*‖a‖ ≤ 1 := p.control.period
      (by change (i:ℝ)+reserve R D ≤ a⁻¹.re at hi; linarith [reserve_pos R D])
    linarith
  change |(a*path h a W w i).im-a.re*z.im| ≤ _
  rw [abs_le] at ht hl ⊢
  constructor <;> linarith

theorem Passage.ends (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (ha : 0 < a.re) (hy : ∀ᶠ i in l, y i ∈ wide N) :
    (Tendsto (fun i => (y i).im) l atTop → Tendsto (projected h a W N ∘ y) l (𝓝 0)) ∧
    (Tendsto (fun i => (y i).im) l atBot → Tendsto (projected h a W N ∘ y) l (𝓝 (fixedPt h a))) := by
  constructor
  · intro ht
    apply upper_projection
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hy,ht.eventually (eventually_ge_atTop (8*(|R|+3))),
      (ht.const_mul_atTop ha).eventually (eventually_ge_atTop (2*b+4))] with i hi hu hv
    have he := p.phase hn hi (hu.trans (le_abs_self _))
    rw [abs_of_nonneg (mul_nonneg ha.le (by linarith [abs_nonneg R] : 0 ≤ (y i).im)),abs_le] at he
    linarith
  · intro ht
    apply lower_projection
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [hy,ht.eventually (eventually_le_atBot (-(8*(|R|+3)))),
      (ht.const_mul_atBot ha).eventually (eventually_le_atBot (2*b-4))] with i hi hu hv
    have he := p.phase hn hi ((le_neg.mp hu).trans (neg_le_abs _))
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le
      (by linarith [abs_nonneg R] : (y i).im ≤ 0)),abs_le] at he
    linarith

variable {D₀ r R₀ : ℝ} {H : ℂ → ℂ → ℂ} {A : ℂ → ℂ} {U : Set ℂ}

theorem Parameters.variation (q : Parameters D₀ r R₀ ε ρ D R)
    (ho : IsOpen U) (hc : AnalyticOnNhd ℂ A U)
    (hj : AnalyticOnNhd ℂ (uncurry H) (U ×ˢ ball 0 (1/2)))
    (hb : ∀ p ∈ U, H p ∈ baseClass) (ha : MapsTo A U (ball (0:ℂ) r))
    (hs : ∀ p ∈ U, sector (A p)) (hu : ∀ p ∈ U, 32*R ≤ (A p)⁻¹.re)
    (hn : ∀ p ∈ U, (N:ℝ)+reserve R D ≤ (A p)⁻¹.re) (hz : z ∈ wide N) :
    AnalyticOnNhd ℂ (fun p => extended (H p) (A p) (initial (H p) (A p) R) N z) U ∧
    AnalyticOnNhd ℂ (fun p => projected (H p) (A p) (initial (H p) (A p) R) N z) U := by
  let i := index N z
  let w := z-(i:ℂ)
  have hw : w ∈ strip := slice_strip (index_in hz)
  have hm : Motion H A U D₀ ε :=
    ⟨ho,hc,hj,fun p hp => q.setup.provides _ (hb p hp) _ (ha hp) (hs p hp).1⟩
  have hp (p : ℂ) (hx : p ∈ U) := q.start (hb p hx) (ha hx) (hs p hx) (hu p hx)
  let Y := fun j p => path (H p) (A p) (initial (H p) (A p) R) w j
  have hy (j : ℕ) (hj' : j ≤ N) (p : ℂ) (hx : p ∈ U) : Y j p ∈ theta (A p) D :=
    (hp p hx).inside hw (limit_index (hn p hx) hj')
  have hd (j : ℕ) (hj' : j ≤ N) : AnalyticOnNhd ℂ (Y j) U := by
    induction j with
    | zero =>
      have hr : 0 ≤ R := by linarith [q.distance,q.large,precision_large]
      exact (q.setup.variation ho hc hj hb ha hs (q.entry.trans (le_abs_self R))
        (fun p hx => by rw [abs_of_nonneg hr]; linarith [hu p hx,le_abs_self (A p)⁻¹.re]) hw).1
    | succ j ih =>
      have hj₀ := Nat.le_of_succ_le hj'
      intro p hx
      simp only [Y,path_step]
      exact hm.lift_along hx (ih hj₀ p hx) (theta_mono q.exclusion (hy j hj₀ p hx))
  have he := hd i (index_le _ _)
  exact ⟨he,fun p hx => hm.project hx (he p hx)
    ((hp p hx).lift.inputs (hy i (index_le _ _) p hx))⟩

end LeanLibrary.LiftPassage
