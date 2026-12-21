module

public import LeanLibrary.ComplexDynamics.Tuning.CoefficientMotion
public import LeanLibrary.ComplexDynamics.Tuning.Coefficient

/-! Pull back an external motion through one fixed dynamical system.
The stopping time is independent of the parameter. No expansion or
area condition on the nonescaping set is required. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {μ : ℂ → ℂ → ℂ} {a b t z : ℂ} {R r C : ℝ} {U : Set ℂ}
  {p q : ℝ≥0∞} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet

variable {f b₀ e : ℂ → ℂ} {A : Set ℂ}

open scoped Classical in
def propagate (f : ℂ → ℂ) (A : Set ℂ) (b₀ : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | n+1 => fun z => if z ∈ A then
      propagate f A b₀ n (f z) * conj (deriv f z) / deriv f z else b₀ z

theorem propagate_stays (hz : z ∈ staysIn f A) (n : ℕ) :
    propagate f A b₀ n z = 0 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have h : z ∈ A := hz 0
    simp [propagate,h,ih (z:=f z) (fun j => hz (j+1))]

theorem propagate_stable {n : ℕ} (hz : f^[n] z ∉ A) (j : ℕ) (hj : n < j) :
    propagate f A b₀ j z = propagate f A b₀ (n+1) z := by
  induction n generalizing z j with
  | zero =>
    change z ∉ A at hz
    cases j
    · omega
    simp [propagate,hz]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [propagate,ih (z:=f z) hz j (by omega)]

open scoped Classical in
def spread (f : ℂ → ℂ) (A : Set ℂ) (b₀ : ℂ → ℂ) (z : ℂ) :=
  if h : ∃ n : ℕ, f^[n] z ∉ A then propagate f A b₀ (Nat.find h + 1) z else 0

theorem spread_eventually (z : ℂ) :
    ∀ᶠ n in atTop, propagate f A b₀ n z = spread f A b₀ z := by
  classical
  unfold spread
  split
  next h => exact (eventually_gt_atTop (Nat.find h)).mono fun j => propagate_stable (Nat.find_spec h) j
  next h =>
    push Not at h
    exact .of_forall (propagate_stays h)

theorem propagate_measurable (hf : Differentiable ℂ f) (hA : MeasurableSet A)
    (hb : Measurable b₀) (n : ℕ) : Measurable (propagate f A b₀ n) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hd := hf.contDiff.continuous_deriv le_rfl |>.measurable
    exact Measurable.ite hA (((ih.comp hf.continuous.measurable).mul
      (Complex.continuous_conj.measurable.comp hd)).div hd) hb

theorem propagate_bound (hb : ∀ z, ‖b₀ z‖ ≤ (k:ℝ)) (n : ℕ) (z : ℂ) :
    ‖propagate f A b₀ n z‖ ≤ (k:ℝ) := by
  induction n generalizing z with
  | zero => simp [propagate]
  | succ n ih =>
    simp only [propagate]
    split
    · rw [norm_div,norm_mul,Complex.norm_conj]
      by_cases h : deriv f z = 0
      · simp [h]
      rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]
      exact ih _
    exact hb z

theorem propagate_holo (h : Coefficients U μ k R) (n : ℕ) (z : ℂ) :
    DifferentiableOn ℂ (fun t => propagate f A (μ t) n z) U := by
  induction n generalizing z with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    by_cases hz : z ∈ A
    · simp only [propagate,hz]
      exact ((ih (f z)).mul_const _).div_const _
    simpa [propagate,hz] using h.holomorphic z

theorem Coefficients.pull (h : Coefficients U μ k R) (hf : Differentiable ℂ f)
    (hA : MeasurableSet A) (ha : A ⊆ closedBall (0:ℂ) R)
    (hm : ∀ t ∈ U, Measurable (μ t)) :
    Coefficients U (fun t => spread f A (μ t)) k R := by
  have bound (t : ℂ) (ht : t ∈ U) (z : ℂ) : ‖spread f A (μ t) z‖ ≤ (k:ℝ) := by
    obtain ⟨n,hn⟩ := (spread_eventually (f:=f) (A:=A) (b₀:=μ t) z).exists
    rw [← hn]
    exact propagate_bound (h.bound t ht) _ _
  refine ⟨h.domain,h.small,?_,bound,fun t ht => ⟨?_,.of_forall (bound t ht),?_⟩⟩
  · intro z
    by_cases hz : ∃ n : ℕ, f^[n] z ∉ A
    · simp only [spread,dite_eq_left hz]
      exact propagate_holo h _ _
    simp only [spread,dite_eq_right hz]
    exact differentiableOn_const _
  · exact (measurable_of_tendsto_metrizable (propagate_measurable hf hA (hm t ht))
      (tendsto_pi_nhds.mpr fun z => tendsto_const_nhds.congr'
        (EventuallyEq.symm (spread_eventually z)))).aestronglyMeasurable
  · filter_upwards [(h.data t ht).outside] with z h' hz
    have hh := mt (show z ∈ A → z ∈ closedBall (0:ℂ) R from fun h => ha h) hz
    obtain ⟨n,hn,hp⟩ := ((spread_eventually (f:=f) (A:=A) (b₀:=μ t) z).and
      (eventually_gt_atTop 0)).exists
    rw [← hn,propagate_stable (n:=0) (z:=z) hh n hp]
    simp [propagate,hh,h' hz]

/-- Pullbacks of almost-everywhere identities under iterates. -/
def Nonsingular (f : ℂ → ℂ) :=
  ∀ ⦃P : ℂ → Prop⦄, (∀ᵐ z ∂volume, P z) → ∀ᵐ z ∂volume, P (f z)

theorem Nonsingular.iter (hf : Nonsingular f) (n : ℕ) : Nonsingular (f^[n]) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun _ h => hf (ih h)

theorem nonsingular_quadratic (a : ℂ) (n : ℕ) : Nonsingular ((quadraticMap a)^[n]) :=
  Nonsingular.iter (f:=quadraticMap a) (fun _ => quadratic_ae a) n

theorem spread_unique (hf : Nonsingular f)
    (ho : ∀ᵐ z ∂volume, z ∉ A → e z = b₀ z)
    (hz : ∀ᵐ z ∂volume, z ∈ staysIn f A → e z = 0)
    (hi : ∀ᵐ z ∂volume, z ∈ A → e z = e (f z) * conj (deriv f z) / deriv f z) :
    e =ᵐ[volume] spread f A b₀ := by
  classical
  have h (n : ℕ) : ∀ᵐ z ∂volume, f^[n] z ∉ A → e z = propagate f A b₀ (n+1) z := by
    induction n with
    | zero =>
      filter_upwards [ho] with z h' hn
      change z ∉ A at hn
      simp [propagate,hn,h' hn]
    | succ n ih =>
      filter_upwards [ho,hi,hf ih] with z h' h'' hh hn
      by_cases ha : z ∈ A
      · rw [h'' ha,hh hn]
        simp [propagate,ha]
      simp [propagate,ha,h' ha]
  filter_upwards [hz,ae_all_iff.mpr h] with z h' hh
  unfold spread
  split
  next he => exact hh _ (Nat.find_spec he)
  next he =>
    push Not at he
    exact h' he

end Variation

end LeanLibrary.Tuning
