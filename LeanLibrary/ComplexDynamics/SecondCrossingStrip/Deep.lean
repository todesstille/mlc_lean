module

public import LeanLibrary.ComplexDynamics.SecondCrossingStrip.Traverse

/-! SecondCrossingStrip — Deep. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondCrossingStrip

open Complex Function Set Filter Metric Topology
open LeanLibrary.OuterBridge LeanLibrary.HyperbolicComponents
open LeanLibrary.ExternalEscape LeanLibrary.GreenContinuity LeanLibrary.ParameterHeight
open LeanLibrary.ParameterRays LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate
open LeanLibrary.SecondPhaseCut LeanLibrary.SecondAccessCap LeanLibrary.TunedParentChoice
open LeanLibrary.SecondPhysicalWindow LeanLibrary.SecondPhaseBand
open LeanLibrary.Tuning LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicDirections LeanLibrary.SharpSecondCap LeanLibrary.DynamicalRays
open scoped ComplexConjugate
open LeanLibrary.Tuning.Root LeanLibrary.ClosedWake LeanLibrary.PeriodicParameterPair
variable {q m n p A : ℕ} {u w v z e : ℂ} {B C H ε x σ r t : ℝ}

theorem early (hε : ε ≤ 1) (hr : r ∈ ({1,(2:ℝ)^q} : Set ℝ))
    (ht : t < ε*(r/2^(q*m))) (hp : p+A+1 ≤ m) :
    2^((p+A)*q)*t < 1 := by
  have hh : r ≤ (2:ℝ)^q := by
    rcases (show r = 1 ∨ r = 2^q by simpa using hr) with rfl|rfl
    · exact one_le_pow₀ (by norm_num)
    exact le_rfl
  have hu : 0 ≤ r := by
    rcases (show r = 1 ∨ r = 2^q by simpa using hr) with rfl|rfl <;> positivity
  have hl := ht.trans_le ((mul_le_of_le_one_left (by positivity) hε).trans
    (div_le_div_of_nonneg_right hh (by positivity)))
  refine (mul_lt_mul_of_pos_left hl (by positivity : 0 < (2:ℝ)^((p+A)*q))).trans_le ?_
  rw [← mul_div_assoc,div_le_one (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by
    rw [← Nat.succ_mul,Nat.mul_comm q m]; exact Nat.mul_le_mul_right q hp)

theorem translated_point (h : 0 < -(e.re*z.im)) (h' : -(e.re*z.im) ≤ B)
    (he : e = 1 ∨ e = -1) (hx : |z.re - ((m:ℝ)-p)| ≤ 1) :
    ∃ w : ℂ, ‖w‖ ≤ B+1 ∧ point q m e z = point q p e w := by
  have hi : |z.im| ≤ B := by
    rcases he with rfl|rfl <;> simp at h h' <;> rw [abs_le] <;> constructor <;> linarith
  refine ⟨z-((m:ℂ)-p),?_,?_⟩
  · apply (norm_le_abs_re_add_abs_im _).trans
    simp only [sub_re,sub_im,natCast_re,natCast_im,sub_zero]
    linarith
  unfold SecondPhysicalWindow.point
  rw [show (p:ℂ)-(z-(m-p)) = m-z by ring]

def Deep (q m A : ℕ) (D : ℝ) (t : ℝ) (z : ℂ) :=
  ∀ p : ℕ, D ≤ |(p:ℝ)-m| → (p+A+5 ≤ 2*m) →
    |z.re - ((m:ℝ)-p)| ≤ 1 → 2^((p+A)*q)*t < 1

theorem deep (B : ℝ) (A : ℕ) :
    ∃ D > (0:ℝ), ∃ N : ℕ, ∀ q ≥ N, ∀ m ≥ N, ∀ x ∈ ({firstAngle q,2*firstAngle q} : Set ℝ),
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ r ∈ ({1,(2:ℝ)^q} : Set ℝ),
    ∀ e : ℂ, (e = 1 ∨ e = -1) →
    let v := direction (x+σ*r*firstAngle (q*m))
    scaled q m e (parameterRay v (top q m)) ≤ m →
    ∀ ε : ℝ, ε ≤ 1 → ∀ t > (0:ℝ), t < ε*(r/2^(q*m)) → ∀ z : ℂ,
    parameterRay v t = point q m e z → 0 < -(e.re*z.im) → -(e.re*z.im) ≤ B →
      Deep q m A D t z := by
  obtain ⟨L,N,hN⟩ := low_from_top (B+1) A
  refine ⟨((L+A+1:ℕ):ℝ),by positivity,N,?_⟩
  intro q hq m hm x hx σ hσ r hr e he v hv ε hε t ht ht' z hz hz' hz'' p hd hp ha
  rcases le_abs.mp hd with h|h
  · have hh : m+(L+A+1) ≤ p := by
      exact_mod_cast (show (m:ℝ)+((L+A+1:ℕ):ℝ) ≤ p by linarith)
    obtain ⟨w,hw,hw'⟩ := translated_point (q := q) hz' hz'' he ha
    exact hN q hq m hm _ hx _ hσ _ hr _ he hv p (by omega) hp w hw t ht (hz.trans hw')
  have hh : p+(L+A+1) ≤ m := by
    exact_mod_cast (show (p:ℝ)+((L+A+1:ℕ):ℝ) ≤ m by linarith)
  exact early hε hr ht' (by omega)

end LeanLibrary.SecondCrossingStrip
