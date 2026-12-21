module

public import LeanLibrary.ComplexDynamics.DigitReturn.Uniform

/-! Two-sided estimates on every interval of every physical schedule. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DigitReturn

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {F G Φ : ℂ → ℂ → ℂ} {A g b : ℂ → ℂ} {s z a v : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem quadratic_family (r : ℝ) : DiskFamily (fun _ => Qzero) (fun _ => univ) r :=
  ⟨fun _ _ => Or.inl ⟨rfl,rfl⟩,fun _ h =>
    (quadratic_base.analytic _ h.2).comp (f := Prod.snd) analyticAt_snd⟩

def deviation (r C : ℝ) (l : ℕ) := 2*errDigit r + |C| + l + 1

theorem deviation_pos (hr : 0 < r) : 0 < deviation r C l := by
  unfold deviation errDigit lossR
  positivity

theorem clock {f T P : ℂ → ℂ} {τ : ℕ → ℕ} {u x : ℂ}
    (hd : |(|a⁻¹.re| - |(m:ℝ)|)| ≤ 2*errDigit r)
    (ht : Trace f S T P (|a⁻¹.re|-C) l u x n τ)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ n) :
    |(((τ j:ℝ)-τ i) - ((j:ℝ)-i)*|(m:ℝ)|)| ≤ ((j:ℝ)-i)*deviation r C l := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    obtain ⟨_,hl,hu⟩ := ht.clock j hj
    have hh := abs_le.mp (ih (Nat.le_of_succ_le hj))
    have hb := abs_le.mp hd
    unfold deviation at hh ⊢
    rw [Nat.cast_succ]
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self C,neg_le_abs C,Nat.cast_nonneg (α := ℝ) l]

theorem Step.schedules (d : Step F Ω r s m G Φ l μ C) (hv : v ∈ ball (0:ℂ) r) :
    let a := parameter F r s m v
    let f := twist (F a) (turn a)
    let T := twist (G v) (turn v)
    ∃ Z, Lifts f (source (Ω a) a) T (source (domains Φ v) v) Z (|a⁻¹.re|-C) l ∧
      ∀ {u x n τ}, Trace f (source (Ω a) a) T Z (|a⁻¹.re|-C) l u x n τ →
        ∀ {i j : ℕ}, i ≤ j → j ≤ n →
          |(((τ j:ℝ)-τ i) - ((j:ℝ)-i)*|(m:ℝ)|)| ≤ ((j:ℝ)-i)*deviation r C l := by
  obtain ⟨_,he,Z,hZ⟩ := d.physical hv
  exact ⟨Z,hZ,fun {_ _ _ _} ht _ _ hi hj => clock he ht hi hj⟩

end LeanLibrary.DigitReturn
