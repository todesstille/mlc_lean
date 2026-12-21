module

public import LeanLibrary.ComplexDynamics.Surgery.Annular

/-! Exterior charts in inverted disk coordinates. Bounds near infinity and near the compact set. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.ReturnFilledSet
variable {A B D : Set ℂ} {X : Exterior A} {Y : Exterior B} {d : ℕ} {q : ℂ → ℂ}
  {M r s t : ℝ} {σ : ℝ → ℝ} {z : ℂ}

def tube (X : Exterior A) (s : ℝ) : Set ℂ := {x | x ∈ Aᶜ → s < ‖X.coord x‖}

theorem mem_tube (X : Exterior A) (s : ℝ) : A ⊆ tube X s :=
  fun _ hz h => False.elim (h hz)

theorem open_tube (X : Exterior A) (hs : s < 1) : IsOpen (tube X s) := by
  obtain ⟨U,hU,hA,h⟩ := X.edge hs
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  by_cases hn : x ∈ A
  · exact mem_of_superset (hU.mem_nhds (hA hn)) (fun y hy => h y hy)
  · filter_upwards [((X.coordA x hn).continuousAt.norm.eventually
      (lt_mem_nhds (hx hn)))] with y hy using fun _ => hy

theorem coord_ne (X : Exterior A) (hz : z ∈ Aᶜ) : deriv X.coord z ≠ 0 := by
  have he : X.point ∘ X.coord =ᶠ[𝓝 z] id :=
    (X.compact.isClosed.isOpen_compl.eventually_mem hz).mono fun _ h => (X.back h).2
  have ha := (X.coordA z hz).differentiableAt
  have hb := (X.pointA _ (X.back hz).1).differentiableAt
  have h := (deriv_comp z hb ha).symm.trans (he.deriv_eq.trans (deriv_id _))
  exact right_ne_zero_of_mul_eq_one h

theorem point_ne (X : Exterior A) (hz : z ∈ puncturedBall) : deriv X.point z ≠ 0 := by
  have ho : IsOpen puncturedBall := isOpen_ball.sdiff isClosed_singleton
  have he : X.coord ∘ X.point =ᶠ[𝓝 z] id :=
    (ho.eventually_mem hz).mono fun _ h => (X.out h).2
  have ha := (X.pointA z hz).differentiableAt
  have hb := (X.coordA _ (X.out hz).1).differentiableAt
  have h := (deriv_comp z hb ha).symm.trans (he.deriv_eq.trans (deriv_id _))
  exact right_ne_zero_of_mul_eq_one h

theorem comparison (X : Exterior A) (Y : Exterior B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝[≠] (0:ℂ), ‖X.coord (Y.point w)‖ ≤ C * ‖w‖ := by
  have h := (X.asymptotic.comp Y.point_inf).div
    (((Y.pole 0 (mem_ball_self one_pos)).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s:={0}ᶜ))) Y.residue
  let C := ‖X.num 0 / Y.num 0‖ + 1
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [h.norm.eventually (gt_mem_nhds (show ‖X.num 0 / Y.num 0‖ < C from
    lt_add_one _)),disk_event,Y.point_inf.eventually (eventually_ne_cobounded 0)] with w hw hw' hn
  change ‖X.coord (Y.point w) * Y.point w / Y.num w‖ < C at hw
  rw [Y.identity hw',mul_div_mul_right _ _ hn,norm_div] at hw
  exact ((div_lt_iff₀ (norm_pos_iff.mpr (disk_ne hw'))).mp hw).le

theorem scale_bound (X : Exterior A) (Y : Exterior B) (hd : 0 < d) :
    ∀ᶠ M : ℝ in atTop, ∀ z ∈ puncturedBall,
      ‖X.coord (Y.point (z^d * Complex.exp (-(M:ℂ))))‖ ≤ (1/2:ℝ) * ‖z‖ := by
  obtain ⟨C,hC,h⟩ := comparison X Y
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp h
  have hlim : Tendsto (fun M : ℝ => Real.exp (-M)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  filter_upwards [hlim.eventually (gt_mem_nhds hδ),
    (hlim.const_mul C).eventually (gt_mem_nhds (show C*0 < (1/2:ℝ) by norm_num))]
    with M h1 h2 z hz
  have hn : ‖z‖ ^ d ≤ ‖z‖ := pow_le_of_le_one (norm_nonneg _) (disk_lt hz).le hd.ne'
  have he : ‖z^d * Complex.exp (-(M:ℂ))‖ = ‖z‖ ^ d * Real.exp (-M) := by
    rw [norm_mul,norm_pow,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
  have hw : z^d * Complex.exp (-(M:ℂ)) ∈ ball (0:ℂ) δ := by
    rw [mem_ball_zero_iff,he]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (hn.trans (disk_lt hz).le)).trans_lt h1
  refine (hδ' ⟨hw,mul_ne_zero (pow_ne_zero _ (disk_ne hz)) (Complex.exp_ne_zero _)⟩).trans ?_
  rw [he,mul_comm (‖z‖ ^ d),← mul_assoc]
  exact mul_le_mul h2.le hn (by positivity) (by norm_num)

theorem exterior_leading (X : Exterior A) (Y : Exterior B) (hd : 0 < d)
    {c : ℂ} (hc : c ≠ 0) (hg : ∀ᶠ z in cobounded ℂ, g z = Y.point ((X.coord z)^d * c)) :
    Leading g d (Y.num 0 / ((X.num 0)^d * c)) := by
  let w (z : ℂ) := (X.coord z)^d * c
  have hw : Tendsto w (cobounded ℂ) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_pow hd.ne',zero_mul] using
        ((X.coord_zero.mono_right nhdsWithin_le_nhds).pow d).mul_const c
    · exact X.far.mono fun z hz => mul_ne_zero (pow_ne_zero _ (disk_ne (X.back hz).1)) hc
  have hy := ((Y.pole 0 (mem_ball_self one_pos)).continuousAt.tendsto.comp
    (hw.mono_right nhdsWithin_le_nhds))
  have hl := hy.div ((X.asymptotic.pow d).mul_const c) (mul_ne_zero (pow_ne_zero _ X.residue) hc)
  apply hl.congr'
  filter_upwards [hg,hw.eventually disk_event] with z hz hz'
  simp only [Pi.div_apply,comp_apply]
  rw [Y.identity hz',hz,mul_pow]
  have hn := disk_ne hz'
  change w z * Y.point (w z) / _ = Y.point (w z) / z^d
  rw [show (X.coord z)^d * z^d * c = w z * z^d by unfold w; ring,
    mul_div_mul_left _ _ hn]

theorem escapes (X : Exterior A) {E : Set ℂ} (hE : E ⊆ Aᶜ) (hs : MapsTo g E E)
    (hc : ∀ z ∈ E, ‖X.coord (g z)‖ ≤ (1/2:ℝ) * ‖X.coord z‖) (hz : z ∈ E) :
    Tendsto (fun n : ℕ => g^[n] z) atTop (cobounded ℂ) := by
  have h (n : ℕ) : g^[n] z ∈ Aᶜ := hE (hs.iterate n hz)
  have he (n : ℕ) : ‖X.coord (g^[n] z)‖ ≤ (1/2:ℝ)^n * ‖X.coord z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',pow_succ',mul_assoc]
      exact (hc _ (hs.iterate n hz)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hv : Tendsto (fun n : ℕ => X.coord (g^[n] z)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero_norm he ?_,
      .of_forall fun n => (X.back (h n)).1.2⟩
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const ‖X.coord z‖
  exact (X.point_inf.comp hv).congr' (.of_forall fun n => (X.back (h n)).2)

end LeanLibrary.Surgery
