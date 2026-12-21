module

public import LeanLibrary.ComplexDynamics.FixedDepth.Digits

/-! FixedDepth — Extraction. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FixedDepth

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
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


variable {W : List ℤ} {d : ℕ → ℤ} {w : ℕ → List ℤ} {M : ℕ} {φ : ℕ → ℕ}

inductive Regular : (ℕ → List ℤ) → Prop
  | nil : Regular (fun _ => [])
  | cons {d : ℕ → ℤ} {w : ℕ → List ℤ} (digit : Controlled d) (tail : Regular w) :
      Regular (fun t => d t :: w t)

theorem Regular.subseq (hw : Regular w) (hp : StrictMono φ) : Regular (w ∘ φ) := by
  induction hw with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (hd.subseq hp) ih

theorem extract_word_of_length (hw : ∀ t, (w t).length = l) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Regular (w ∘ φ) := by
  induction l generalizing w with
  | zero =>
    have he : w = fun _ => [] := funext (fun t => List.length_eq_zero_iff.mp (hw t))
    rw [he]
    exact ⟨id,strictMono_id,.nil⟩
  | succ l ih =>
    let d := fun t => (w t).headD 0
    let W := fun t => (w t).tail
    have hu (t) : w t = d t :: W t := by
      have hh := hw t
      unfold d W
      cases he : w t with
      | nil => simp [he] at hh
      | cons => rfl
    obtain ⟨φ,hφ,h⟩ := extract_digit d
    obtain ⟨ψ,hψ,h'⟩ := ih (w := W ∘ φ) (by intro t;simp [W,hw])
    refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
    rw [show w ∘ (φ ∘ ψ) = fun t => ((d ∘ φ) ∘ ψ) t :: ((W ∘ φ) ∘ ψ) t from
      funext (fun t => hu (φ (ψ t)))]
    exact .cons (h.subseq hψ) h'

theorem extract_word (hw : ∀ t, (w t).length ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Regular (w ∘ φ) := by
  have hh : ∃ᶠ t in atTop, ∃ i ∈ Iic M, (w t).length = i :=
    (Eventually.of_forall (fun t => ⟨_,hw t,rfl⟩)).frequently
  obtain ⟨i,_,hi⟩ := (frequently_exists_finite (finite_Iic _)).mp hh
  obtain ⟨φ,hφ,h⟩ := extraction_forall_of_frequently
    (P := fun _ t => (w t).length = i) (fun _ => hi)
  obtain ⟨ψ,hψ,h'⟩ := extract_word_of_length (w := w ∘ φ) h
  exact ⟨φ ∘ ψ,hφ.comp hψ,h'⟩

theorem extract_all {s : ℕ → ℕ → List ℤ} (hw : ∀ t, ∀ i < n, (s t i).length ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i < n, Regular (fun t => s (φ t) i) := by
  induction n with
  | zero => exact ⟨id,strictMono_id,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨φ,hφ,h⟩ := ih (fun t i hi => hw t i (by omega))
    obtain ⟨ψ,hψ,h'⟩ := extract_word (w := fun t => s (φ t) n)
      (fun t => hw _ n (Nat.lt_succ_self _))
    refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · exact h'
    exact (h i hl).subseq hψ

end LeanLibrary.FixedDepth
