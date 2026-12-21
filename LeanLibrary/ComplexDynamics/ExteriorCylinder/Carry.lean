module

public import LeanLibrary.ComplexDynamics.ExteriorCylinder.Setup

public import LeanLibrary.ComplexDynamics.RotationSheets.Result
public import LeanLibrary.ComplexDynamics.ParameterHeight.Result

/-! ExteriorCylinder — Carry. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorCylinder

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

def Carries (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ) (r : ℝ)
    (α : ℂ → ℂ) (D : ℂ → Set ℂ) :=
  ∀ p ∈ ball (0:ℂ) r, Exterior (twist (F p) (turn p)) (source (Ω p) p) (D p) (α p ∉ baseSet)

theorem carries_zero (r : ℝ) :
    Carries (fun _ => Qzero) (fun _ => univ) r id start := fun a _ => initial a

variable {α : ℂ → ℂ}

theorem advance (b : Settings d L R Y l μ C δ r K) (f : DiskFamily F Ω r)
    (hs : Sign s) (hm : K < |(m:ℝ)|) (h : Carries F Ω r α D) :
    let A := parameter F r s m
    let D' := newSet Y F Ω A s D
    Carries (newFamily R F Ω A s) (domains (normFamily R F Ω A s)) r (α ∘ A) D' ∧
      ∀ p ∈ ball (0:ℂ) r, ∀ w ∈ OrbitComparison.band (|(A p)⁻¹.re|-C+1),
        project (A p) s w ∈ D' p ↔ surface Y (F (A p)) (Ω (A p)) (A p) s w ∈ D (A p) := by
  intro A D'
  have hc := (b.step f hs hm).chart
  have move (p) (hp : p ∈ ball (0:ℂ) r) := by
    have hh := ball_subset_ball (half_le_self b.radius.pos.le) (hc.maps hp)
    exact descend b.pick (f.based _ hh) (ball_subset_ball b.fits (hc.maps hp))
      (b.window (hc.maps hp)) (hc.sectorial p hp) hs b.margin (h _ hh)
  refine ⟨?_,fun p hp => (move p hp).2⟩
  intro p hp
  have e := (move p hp).1
  unfold PetalExtension.source at e
  rw [hc.turn_output hp] at e
  exact e

theorem mark_iff (h : Carries F Ω r α D) (hz : z ∈ ball (0:ℂ) r)
    (ho : ∀ i < n, (twist (F z) (turn z))^[i] criticalValue ∈ source (Ω z) z) :
    (twist (F z) (turn z))^[n] criticalValue ∈ D z ↔ α z ∉ baseSet :=
  ((h _ hz).inv.orbit ho).trans (h _ hz).mark

end LeanLibrary.ExteriorCylinder
