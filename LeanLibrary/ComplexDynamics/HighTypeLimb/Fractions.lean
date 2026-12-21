module

public import LeanLibrary.ComplexDynamics.LimbTransfer.Result

/-! The continued fractions with signed numerators in Kapiamba's formulation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HighTypeLimb

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

/-- Each pair is the signed unit numerator and a positive partial denominator. -/
def valueCF : List (ℤ × ℕ) → ℚ
  | [] => 0
  | (e,a)::w => (e:ℚ)/((a:ℚ) + valueCF w)

def digits (M : ℕ) (w : List (ℤ × ℕ)) :=
  ∀ d ∈ w, (d.1 = 1 ∨ d.1 = -1) ∧ M ≤ d.2

def HT (M : ℕ) (θ : ℚ) :=
  ∃ w, w ≠ [] ∧ digits M w ∧ valueCF w = θ

def convertCF (s : ℤ) : List (ℤ × ℕ) → List ℤ
  | [] => []
  | (e,a)::w => (s*e*a) :: convertCF (-(s*e)) w

theorem digits_cons {M a : ℕ} {e : ℤ} {w : List (ℤ × ℕ)} :
    digits M ((e,a)::w) ↔ ((e = 1 ∨ e = -1) ∧ M ≤ a) ∧ digits M w := by
  simp [digits]

theorem conversion {M : ℕ} {w : List (ℤ × ℕ)} (hw : digits M w) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hk : K < M) :
    ratio (convertCF s w) = s * valueCF w ∧
    LargeList K (convertCF s w) ∧ (convertCF s w).length = w.length := by
  induction w generalizing s with
  | nil => simp [convertCF,ratio,valueCF,LargeList]
  | cons d w ih =>
    obtain ⟨e,a⟩ := d
    obtain ⟨⟨he,ha⟩,ht⟩ := digits_cons.mp hw
    have hu : -(s*e) = 1 ∨ -(s*e) = -1 := by
      rcases hs with rfl|rfl <;> rcases he with rfl|rfl <;> norm_num
    obtain ⟨hv,hl,hn⟩ := ih ht hu
    rw [convertCF]
    refine ⟨?_,?_,by simp [hn]⟩
    · rw [ratio,hv,valueCF]
      rcases hs with rfl|rfl <;> rcases he with rfl|rfl <;>
        simp [neg_sub_left,div_eq_mul_inv,add_comm] <;> rw [← neg_add,inv_neg]
    intro m hm
    rcases List.mem_cons.mp hm with rfl|h
    · have h : K < (a:ℝ) := hk.trans_le (by exact_mod_cast ha)
      rcases hs with rfl|rfl <;> rcases he with rfl|rfl <;> simpa
    exact hl _ h

theorem written {M : ℕ} (ht : HT M θ) (hk : K < M) : Written K θ := by
  obtain ⟨w,hn,hw,rfl⟩ := ht
  obtain ⟨he,hl,hd⟩ := conversion hw (s := 1) (Or.inl rfl) hk
  rw [Int.cast_one,one_mul] at he
  cases h : convertCF 1 w with
  | nil => exact False.elim (hn (by rw [h] at hd;simpa using hd.symm))
  | cons m z => exact ⟨m,z,h ▸ hl,h ▸ he⟩

end LeanLibrary.HighTypeLimb
