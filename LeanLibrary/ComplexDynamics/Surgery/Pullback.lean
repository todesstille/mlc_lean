module

public import LeanLibrary.ComplexDynamics.Beltrami.Result

/-! Invariant Beltrami coefficients for an orbit meeting the distortion locus at most once.
The values on critical points are chosen without dividing by a nonzero Jacobian. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

/-- The nonconformal part of the differential can be encountered at most once. -/
def SinglePass (g b : ℂ → ℂ) : Prop :=
  ∀ z, b z ≠ 0 → ∀ n : ℕ, b (g^[n] (g z)) = 0

/-- Equality of the two complex structures, written without quotients. -/
def Invariant (g a b μ : ℂ → ℂ) : Prop :=
  ∀ z, b z + μ (g z) * conj (a z) = μ z * (a z + μ (g z) * conj (b z))

/-- The affine recursion agrees with pullback because a nonzero b forces
the tail to vanish. At a critical point the selected value is zero. -/
def stage (g a b : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | n+1 => fun z => (b z + stage g a b n (g z) * conj (a z)) / a z

theorem stage_succ (n : ℕ) (z : ℂ) :
    stage g a b (n+1) z = (b z + stage g a b n (g z) * conj (a z)) / a z := rfl

theorem stage_measurable (hg : Measurable g) (ha : Measurable a) (hb : Measurable b)
    (n : ℕ) : Measurable (stage g a b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (hb.add ((ih.comp hg).mul (Complex.continuous_conj.measurable.comp ha))).div ha

theorem stage_zero {z : ℂ} (hz : ∀ i : ℕ, b (g^[i] z) = 0) (n : ℕ) :
    stage g a b n z = 0 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have h : b z = 0 := hz 0
    rw [stage_succ,h,ih (z:=g z) (fun i => hz (i+1))]
    simp

theorem SinglePass.stable (hs : SinglePass g b) (a : ℂ → ℂ) (z : ℂ) :
    ∃ c : ℂ, ∀ᶠ n in atTop, stage g a b n z = c := by
  by_cases hn : ∀ i : ℕ, b (g^[i] z) = 0
  · exact ⟨0,.of_forall (stage_zero hn)⟩
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  induction i generalizing z with
  | zero =>
    refine ⟨b z / a z,eventually_atTop.mpr ⟨1,?_⟩⟩
    rintro (_|n) h
    · omega
    · rw [stage_succ,stage_zero (hs z hi)]
      simp
  | succ i ih =>
    obtain ⟨c,hc⟩ := ih (g z) hi
    obtain ⟨m,hm⟩ := eventually_atTop.mp hc
    refine ⟨(b z + c * conj (a z)) / a z,eventually_atTop.mpr ⟨m+1,?_⟩⟩
    rintro (_|n) h
    · omega
    · rw [stage_succ,hm n (by omega)]

theorem SinglePass.bound (hs : SinglePass g b) (hb : ∀ z, ‖b z‖ ≤ (k:ℝ) * ‖a z‖)
    (n : ℕ) (z : ℂ) : ‖stage g a b n z‖ ≤ (k:ℝ) := by
  induction n generalizing z with
  | zero => simp [stage]
  | succ n ih =>
    rw [stage]
    by_cases ha : a z = 0
    · simp [ha]
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr ha)]
    by_cases hz : b z = 0
    · rw [hz,zero_add,norm_mul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (ih _) (norm_nonneg _)
    · rw [stage_zero (hs z hz),zero_mul,add_zero]
      exact hb z

theorem SinglePass.integrate (hs : SinglePass g b) (hg : Measurable g)
    (ha : Measurable a) (hb : Measurable b) (hle : ∀ z, ‖b z‖ ≤ (k:ℝ) * ‖a z‖) :
    ∃ μ, Measurable μ ∧ (∀ z, ‖μ z‖ ≤ (k:ℝ)) ∧ Invariant g a b μ ∧
      ∀ z, (∀ n : ℕ, b (g^[n] z) = 0) → μ z = 0 := by
  choose μ hm using hs.stable a
  have hz (z : ℂ) (h : ∀ n : ℕ, b (g^[n] z) = 0) : μ z = 0 := by
    obtain ⟨n,hn⟩ := (hm z).exists
    exact hn.symm.trans (stage_zero h n)
  refine ⟨μ,measurable_of_tendsto_metrizable (stage_measurable hg ha hb)
    (tendsto_pi_nhds.mpr fun z => tendsto_const_nhds.congr' ((hm z).mono fun _ h => h.symm)),?_,?_,hz⟩
  · intro z
    obtain ⟨n,hn⟩ := (hm z).exists
    exact hn ▸ hs.bound hle n z
  intro z
  have h0 : μ (g z) * conj (b z) = 0 := by
    by_cases h : b z = 0
    · simp [h]
    · rw [hz _ (hs z h),zero_mul]
  rw [h0,add_zero]
  by_cases hn : a z = 0
  · have hb' : b z = 0 := norm_le_zero_iff.mp (by simpa [hn] using hle z)
    simp [hn,hb']
  obtain ⟨m,hm'⟩ := eventually_atTop.mp (hm z)
  obtain ⟨n,h1,h2⟩ := ((hm (g z)).and (eventually_ge_atTop m)).exists
  have he := hm' (n+1) (by omega)
  rw [stage_succ,h1] at he
  exact (div_eq_iff hn).mp he

end LeanLibrary.Surgery
