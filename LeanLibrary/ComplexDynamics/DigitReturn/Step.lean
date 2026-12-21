module

public import LeanLibrary.ComplexDynamics.DigitReturn.Width

/-! One large signed digit at either end, with paths and the unchanged parameter disk. -/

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

/-- A family with its physical domains. -/
structure DiskFamily (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ) (r : ℝ) : Prop where
  based : ∀ u ∈ ball (0:ℂ) r, Based (F u) (Ω u)
  joint : AnalyticOnNhd ℂ (uncurry F) (ball 0 r ×ˢ ball 0 (1/2))

theorem DiskFamily.holomorphic (d : DiskFamily F Ω r) : HolomorphicBase F r :=
  ⟨fun _ hu => (d.based _ hu).base,d.joint⟩

def domains (Φ : ℂ → ℂ → ℂ) (u : ℂ) := Φ u '' domainV

structure Step (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ) (r : ℝ) (s : ℂ) (m : ℤ)
    (G Φ : ℂ → ℂ → ℂ) (l : ℕ) (μ C : ℝ) : Prop where
  sign : Sign s
  large : Large r m
  chart : Change F r s m (parameter F r s m)
  result : FamilyReturn.Returns (F ∘ parameter F r s m) (Ω ∘ parameter F r s m)
    (parameter F r s m) (ball 0 r) G Φ id l μ C

theorem Step.next (d : Step F Ω r s m G Φ l μ C) : DiskFamily G (domains Φ) r :=
  ⟨fun v hv => Or.inr ⟨Φ v,(d.result.extends_on _ hv).represents,rfl⟩,
    FamilyReturn.common_disk d.result.normal d.result.extends_on⟩

theorem Step.physical (d : Step F Ω r s m G Φ l μ C) (hv : v ∈ ball (0:ℂ) r) :
    let a := parameter F r s m v
    μ ≤ |a⁻¹.re|-C ∧ |(|a⁻¹.re| - |(m:ℝ)|)| ≤ 2*errDigit r ∧
    ∃ Z, Lifts (twist (F a) (turn a)) (source (Ω a) a)
      (twist (G v) (turn v)) (source (domains Φ v) v) Z (|a⁻¹.re|-C) l :=
  ⟨d.result.width _ hv,d.chart.width d.sign hv,d.result.lifts _ hv⟩

theorem recenter (hc : Change F r s m A)
    (e : FamilyReturn.Returns (F ∘ A) (Ω ∘ A) A (ball 0 r) G Φ
      (fun p => -angle (F (A p)) (A p) s) l μ C) :
    FamilyReturn.Returns (F ∘ A) (Ω ∘ A) A (ball 0 r) G Φ id l μ C := by
  refine ⟨e.normal,fun _ _ => analyticAt_id,e.extends_on,e.width,?_⟩
  intro v hv
  obtain ⟨Z,hZ⟩ := e.lifts v hv
  unfold PetalExtension.source at hZ
  rw [hc.turn_output hv] at hZ
  exact ⟨Z,hZ⟩

end LeanLibrary.DigitReturn
