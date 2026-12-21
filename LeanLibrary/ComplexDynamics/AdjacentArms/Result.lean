module

public import LeanLibrary.ComplexDynamics.AdjacentArms.Narrow

/-! AdjacentArms — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AdjacentArms

open Complex Function Set Filter Metric Topology

open LeanLibrary.LiftedFamily LeanLibrary.OuterBridge LeanLibrary.PrimaryRotationSize
open LeanLibrary.PrimaryCubicUpper LeanLibrary.MeridianArc LeanLibrary.AdjacentCuts
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.CardioidPortrait
open LeanLibrary.HyperbolicComponents LeanLibrary.BottomCut LeanLibrary.TraceBarrier
open LeanLibrary.PeriodicDirections LeanLibrary.UnitFractionOrbit LeanLibrary.CriticalShot
variable {B R : ℝ} {n p m : ℕ} {x y a c : ℂ} {V : Set ℂ}

open LeanLibrary.RotationSheets LeanLibrary.LimbSheets LeanLibrary.TowerBarrier
open LeanLibrary.RationalAttachments LeanLibrary.SignedPrimarySize
variable {θ : ℚ}

theorem rational_wake (hd : 1 < θ.den) :
    ∃ α β p, WakeData α β p (param (θ:ℂ)) := by
  have hb := angle_order θ
  generalize θ.den = d at hd hb
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨_,h,_⟩ := PrimaryComponent.unique_primary_component hd hb
    obtain ⟨α,β,ha,_⟩ := PrimaryWake.primary_parameter_pair hd hb
    exact ⟨α,β,d,(PrimaryWake.primary_wake hd hb h ha).1⟩

theorem positive :
    ∃ C > (0:ℝ), ∀ t : ℝ, 0 < t → ∀ {α β p}, WakeData α β p (param t) →
    ∀ x, param x = param t → ∀ D, BoundedLimb x D → diam D ≤ C*t^2 := by
  obtain ⟨K,hK,hk⟩ := BoundedTransfer.transfer
  obtain ⟨B,hB,h⟩ := narrow
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hk' : 0 < K := by linarith
  refine ⟨max (32*B*K) (5*((N:ℝ)+2)^2),lt_max_of_lt_left (by positivity),?_⟩
  intro t ht α β p hw x hx D hD
  have hf : param t ∈ closure mainCardioid := by
    rw [← Tuning.closed_cardioid_image]
    refine ⟨LogarithmicRotation.turn t,?_,rfl⟩
    rw [BoundaryExtension.closedDisk,mem_closedBall_zero_iff]
    simp [LogarithmicRotation.turn,LogarithmicRotation.kappa,Complex.norm_exp]
  have hc := cardioid_two hf (Tuning.vertex_frontier hw)
  let m := ⌊t⁻¹⌋₊
  have hm : (m:ℝ) ≤ t⁻¹ := Nat.floor_le (by positivity)
  have hl : t⁻¹ < (m:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases hn : N+1 ≤ m
  · let a : ℂ := ((m:ℝ)-t⁻¹:ℝ)
    have ha : a.im = 0 := ofReal_im _
    have ha' : ‖a‖ < 1 := by
      rw [show a = ((m:ℝ)-t⁻¹:ℝ) from rfl,norm_real,Real.norm_eq_abs,abs_lt]
      constructor <;> linarith
    have he : angle m a = (t:ℂ) := by simp [angle,a]
    obtain ⟨_,V,hV,_⟩ := classify hw hc
    have hg := hk hw hc hV hx hD
    rw [← he] at hV hw
    have hj := (hN m (by omega) a ha ha' hw V hV).2
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have htm : 1 ≤ 2*t*m := by
      have hh := (inv_le_iff_one_le_mul₀ ht).mp (by linarith : t⁻¹ ≤ 2*m)
      linarith
    have hb : 8*B / (m:ℝ)^2 ≤ 32*B*t^2 := by
      rw [div_le_iff₀ (by positivity)]
      have hm'' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one htm 2) hB.le
      linarith
    refine hg.trans ((mul_le_mul_of_nonneg_left (hj.trans hb) hk'.le).trans ?_)
    rw [show K*(32*B*t^2) = 32*B*K*t^2 by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  rw [← hx] at hw hc
  have hm' : (m:ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
  have hh := (inv_le_iff_one_le_mul₀ ht).mp (by linarith : t⁻¹ ≤ (N:ℝ)+2)
  have hb : 5 ≤ 5*((N:ℝ)+2)^2*t^2 := by
    linarith [pow_le_pow_left₀ zero_le_one hh 2]
  exact (BoundedTransfer.uniform_diam hw hc hD).trans
    (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

theorem rational :
    ∃ C > (0:ℝ), ∀ θ : ℚ, 1 < θ.den →
      ∀ x, param x = param (θ:ℂ) → ∀ D, BoundedLimb x D → diam D ≤ C*(θ:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := positive
  have hu (θ : ℚ) (hd : 1 < θ.den) (ht : 0 < θ) (x : ℂ)
      (hx : param x = param (θ:ℂ)) (D : Set ℂ) (hD : BoundedLimb x D) :
      diam D ≤ C*(θ:ℝ)^2 := by
    obtain ⟨α,β,p,hw⟩ := rational_wake hd
    rw [← Complex.ofReal_ratCast] at hx hw
    exact h _ (by exact_mod_cast ht) hw x hx D hD
  refine ⟨C,hC,?_⟩
  intro θ hd x hx D hD
  rcases lt_trichotomy 0 θ with ht|rfl|ht
  · exact hu θ hd ht x hx D hD
  · simp at hd
  have he : param (reflect x) = param ((-θ:ℚ):ℂ) := by
    rw [parameter,hx,← parameter]
    simp [reflect]
  have hh := hu (-θ) (by rwa [Rat.neg_den]) (neg_pos.mpr ht) _ he _ (image_limb hD)
  simpa only [reflect_iso.diam_image,Rat.cast_neg,neg_sq] using hh

end LeanLibrary.AdjacentArms
