module

public import LeanLibrary.ComplexDynamics.BlockFraction.Ratio

/-! Exact normalized linear-fractional form for arbitrary signed words. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BlockFraction

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

def offset (w : List ℤ) := (ratio w : ℂ)
def size (w : List ℤ) := (ratio w).den

theorem size_pos (w : List ℤ) : 0 < (size w:ℝ) := by
  exact_mod_cast (ratio w).den_pos

theorem size_ne (w : List ℤ) : (size w:ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (ratio w).den_ne_zero

def kernel (b z : ℂ) := z / (1-b*z)

theorem safe (hb : ‖b‖ ≤ 1) (hz : z ∈ ball (0:ℂ) 1) : 1-b*z ≠ 0 := by
  apply sub_ne_zero.mpr
  have hh : ‖b*z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt (mem_ball_zero_iff.mp hz)
  exact fun h => hh.ne (by rw [← h,norm_one])

theorem slack {d e : ℝ} (hd : 0 < d) (he : d+1 ≤ e) :
    1/(e*d) + 1/e ≤ 1/d := by
  have h : 0 < e := by linarith
  field_simp
  linarith

theorem update {d e : ℝ} (hd : 0 < d) (he : d+1 ≤ e)
    (hb : ‖b‖ + 1/d ≤ 1) (hx : ‖x‖ * d = e) :
    ‖b + 1 / (x*(d:ℂ)*(d:ℂ))‖ + 1/e ≤ 1 := by
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_div,norm_one,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hd,hx]
  linarith [slack hd he]

theorem algebra {d : ℂ} (hd : d ≠ 0) (hx : x ≠ 0)
    (hb : 1-b*z ≠ 0) (hu : x - kernel b z/d^2 ≠ 0)
    (hn : 1-(b+1/(x*d*d))*z ≠ 0) :
    (x-kernel b z/d^2)⁻¹ = x⁻¹ + kernel (b+1/(x*d*d)) z/(x*d)^2 := by
  symm
  rw [← one_div (x-kernel b z/d^2),eq_div_iff hu]
  generalize he : b+1/(x*d*d) = y at hn ⊢
  unfold kernel
  generalize hb' : 1-b*z = D at hb ⊢
  generalize hn' : 1-y*z = E at hn ⊢
  field_simp
  rw [← hn',← hb',← he]
  field_simp
  ring

theorem normal_form (hw : Valid L) :
    ∃ b : ℂ, ‖b‖ + 1/(size L:ℝ) ≤ 1 ∧ ∀ z ∈ ball (0:ℂ) 1,
      fractions L z = offset L + kernel b z/(size L:ℂ)^2 := by
  induction L with
  | nil =>
    refine ⟨0,by simp [size,ratio],?_⟩
    intro z _
    simp [offset,size,ratio,kernel,fractions]
  | cons m w ih =>
    obtain ⟨hm,h⟩ := valid_cons.mp hw
    obtain ⟨b,hb,hb'⟩ := ih h
    let x := (m:ℂ)-offset w
    have hx : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (gap hm (center_inside h)))
    have hd := size_pos w
    have he : (size w:ℝ)+1 ≤ size (m::w) := by
      exact_mod_cast (show size w + 1 ≤ size (m::w) from growth hw)
    obtain ⟨he₁,he₂⟩ := den_change (θ := ratio w) hx
    let y := b + 1 / (x*(size w:ℂ)*(size w:ℂ))
    have hy : ‖y‖ + 1/(size (m::w):ℝ) ≤ 1 := by
      simpa only [ofReal_natCast] using update (x := x) hd he hb he₁.symm
    refine ⟨y,hy,?_⟩
    intro z hz
    have bn : ‖b‖ ≤ 1 := by linarith [one_div_pos.mpr hd]
    have yn : ‖y‖ ≤ 1 := by linarith [one_div_pos.mpr (size_pos (m::w))]
    have hg : (m:ℂ)-fractions w z = x-kernel b z/(size w:ℂ)^2 := by
      rw [hb' _ hz,← sub_sub]
    have hu := hg.symm.trans_ne (norm_pos_iff.mp (zero_lt_one.trans (gap hm (maps h hz))))
    have he' : offset (m::w) = x⁻¹ := by simp [offset,ratio,x]
    rw [fractions,comp_apply,fraction,hg,he',show (size (m::w):ℂ)^2 =
      (x*(size w:ℂ))^2 from he₂]
    exact algebra (size_ne w) hx (safe bn hz) hu (safe yn hz)

end LeanLibrary.BlockFraction
