module

public import LeanLibrary.ComplexDynamics.SignedFatouSheet.Result

/-! Local univalent lifts of all nonzero points to the original physical plane. -/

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

theorem reparametrize (e : Sheet F Δ) (ho : IsOpen S) (ha : AnalyticOnNhd ℂ A S) :
    Sheet (F ∘ A) (fun q => {z | q ∈ S ∧ z ∈ Δ (A q)}) := by
  constructor
  · intro p z hz
    have hc : ContinuousAt (fun q : ℂ × ℂ => (A q.1,q.2)) (p,z) :=
      ((ha p hz.1).continuousAt.comp continuousAt_fst).prodMk_nhds continuousAt_snd
    filter_upwards [hc.eventually (e.domain _ _ hz.2),
      (continuousAt_fst (p := (p,z))).preimage_mem_nhds (ho.mem_nhds hz.1)] with q hq hq'
    exact ⟨hq',hq⟩
  · exact fun _ _ h => e.horizontal _ _ h.2
  · exact fun p z h => (e.vertical _ z h.2).comp (ha p h.1)
  exact fun p => (e.injective (A p)).mono (fun _ hz => hz.2)

theorem compose (e : Sheet F Δ) (g : Sheet G Γ) :
    Sheet (fun p z => F p (G p z)) (fun p => {z | z ∈ Γ p ∧ G p z ∈ Δ p}) := by
  constructor
  · intro p z hz
    have hc : ContinuousAt (fun q : ℂ × ℂ => (q.1,G q.1 q.2)) (p,z) :=
      continuousAt_fst.prodMk_nhds (g.joint hz.1)
    filter_upwards [g.domain p z hz.1,hc.eventually (e.domain _ _ hz.2)] with q hq hq'
    exact ⟨hq,hq'⟩
  · exact fun p z h => (e.horizontal p _ h.2).comp (g.horizontal p _ h.1)
  · exact fun p z h => e.along (g.vertical p z h.1) h.2
  intro p x hx y hy he
  exact g.injective p hx.1 hy.1 (e.injective p hx.2 hy.2 he)

/-- A local holomorphic readout in the original quadratic plane. -/
def Readable (α : ℂ → ℂ) (D : ℂ → Set ℂ) (r : ℝ) :=
  ∀ p ∈ ball (0:ℂ) r, ∀ z : ℂ, z ≠ 0 →
    ∃ G Γ, Sheet G Γ ∧ z ∈ Γ p ∧
      ∀ q, ∀ y ∈ Γ q, q ∈ ball (0:ℂ) r ∧
        (y ∈ D q ↔ potential (param (α q)) (G q y) ≠ 0)

theorem base_read (r : ℝ) : Readable id start r := by
  intro p hp z _
  refine ⟨affine,fun q => { _y | q ∈ ball (0:ℂ) r},?_,hp,fun _ _ h => ⟨h,Iff.rfl⟩⟩
  constructor
  · intro q y h
    exact (continuousAt_fst (p := (q,y))).preimage_mem_nhds (isOpen_ball.mem_nhds h)
  · intro q y _
    unfold affine
    fun_prop
  · intro q y _
    unfold affine scale turn
    fun_prop
  intro q x _ y _ he
  exact mul_left_cancel₀ (scale_ne q) (add_right_cancel he)

end LeanLibrary.LocalExteriorLift
