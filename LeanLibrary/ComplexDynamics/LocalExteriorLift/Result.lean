module

public import LeanLibrary.ComplexDynamics.LocalExteriorLift.Digit

/-! LocalExteriorLift — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LocalExteriorLift

open Complex Function Set Filter Metric Topology
open LeanLibrary.CoherentPanel LeanLibrary.PetalSaturation LeanLibrary.FamilyReturn
open LeanLibrary.SignedFamily LeanLibrary.SignedOrbit LeanLibrary.LocatedReturn
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SheetVertex
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PetalExtension LeanLibrary.LiftedFamily LeanLibrary.RotationSheets
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight
open scoped ComplexConjugate

variable {d : Profile} {l n : ℕ} {a s z w : ℂ} {B μ C δ r : ℝ}
variable {h U φ : ℂ → ℂ} {S V E : Set ℂ} {P : Prop}
variable {F G Φ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {A : ℂ → ℂ}
variable {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.AlignedReturn LeanLibrary.LiftSeam LeanLibrary.ReturnHeights
open LeanLibrary.DigitReturn LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
variable {m : ℤ} {K : ℝ} {D : ℂ → Set ℂ}

open LeanLibrary.ExteriorCylinder
open LeanLibrary.MovingFlight
variable {p x y : ℂ} {Δ : ℂ → Set ℂ}

open LeanLibrary.SignedFatouSheet
variable {Γ : ℂ → Set ℂ} {α : ℂ → ℂ}

/-- Only families obtained from the quadratic by the selected signed
operators are admitted. The most recent digit appears first. -/
inductive Generated (R Y : Operator) (r K : ℝ) :
    List (ℂ × ℤ) → (ℂ → ℂ → ℂ) → (ℂ → Set ℂ) → (ℂ → ℂ) → (ℂ → Set ℂ) → Prop
  | start_family : Generated R Y r K [] (fun _ => Qzero) (fun _ => univ) id start
  | push {W F Ω α D s} {m : ℤ} : Generated R Y r K W F Ω α D → Sign s → K < |(m:ℝ)| →
      Generated R Y r K ((s,m)::W) (newFamily R F Ω (parameter F r s m) s)
        (domains (normFamily R F Ω (parameter F r s m) s)) (α ∘ parameter F r s m)
        (newSet Y F Ω (parameter F r s m) s D)

structure Control (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ) (r : ℝ)
    (α : ℂ → ℂ) (D : ℂ → Set ℂ) : Prop where
  model : Model F Ω r α
  escape : Carries F Ω r α D
  opens : IsOpen (Total (ball (0:ℂ) r) D)
  read : Readable α D r

variable {W : List (ℂ × ℤ)}

theorem Generated.control (h : Generated R Y r K W F Ω α D)
    (b : Settings d L R Y l μ C δ r K) : Control F Ω r α D := by
  induction h with
  | start_family =>
    exact ⟨LiftedFamily.initial b.radius,carries_zero r,start_open r,base_read r⟩
  | push _ hs hm ih =>
    have f := ih.model.disk
    exact ⟨ih.model.advance (b.step f hs hm),(advance b f hs hm ih.escape).1,
      next_open b f hs hm ih.escape ih.opens,readable_step b f hs hm ih.escape ih.read⟩

/-- An orbit reaching any nonzero terminal point in a generated family
may be tested by an univalent physical representative in the original
quadratic plane. No bound on the number of digits is required. -/
theorem Generated.detect (h : Generated R Y r K W F Ω α D)
    (b : Settings d L R Y l μ C δ r K)
    (hp : p ∈ ball (0:ℂ) r) (hz : z ≠ 0) :
    ∃ G Γ, Sheet G Γ ∧ z ∈ Γ p ∧
      ∀ q, ∀ y ∈ Γ q, q ∈ ball (0:ℂ) r ∧
        ∀ j : ℕ, (∀ i < j, (twist (F q) (turn q))^[i] criticalValue ∈ source (Ω q) q) →
          (twist (F q) (turn q))^[j] criticalValue = y →
          (α q ∉ baseSet ↔ potential (param (α q)) (G q y) ≠ 0) := by
  have hc := h.control b
  obtain ⟨G,Γ,hG,hw,he⟩ := hc.read p hp z hz
  refine ⟨G,Γ,hG,hw,?_⟩
  intro q y hy
  obtain ⟨hq,hp'⟩ := he q y hy
  refine ⟨hq,?_⟩
  intro j hj hq'
  have hm := mark_iff hc.escape hq hj
  rw [hq'] at hm
  exact hm.symm.trans hp'

end LeanLibrary.LocalExteriorLift
