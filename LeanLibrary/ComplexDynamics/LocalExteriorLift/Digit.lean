module

public import LeanLibrary.ComplexDynamics.LocalExteriorLift.Log

/-! LocalExteriorLift — Digit. -/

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

theorem readable_step (b : Settings d L R Y l μ C δ r K)
    (f : DiskFamily F Ω r) (hs : Sign s) (hm : K < |(m:ℝ)|)
    (h : Carries F Ω r α D) (e : Readable α D r) :
    let A := parameter F r s m
    Readable (α ∘ A) (newSet Y F Ω A s D) r := by
  intro A p hp z hz
  have hc := b.step f hs hm
  have fp := hc.chart.inputs b.radius f.holomorphic f.based b.fits
  obtain ⟨g,Γ,hg,hz',hl,hr,he⟩ := local_log fp hp hs hz
  have hy := signed_sheet b.pick fp hs
  have hw : g p z ∈ strip A (ball 0 r) C p :=
    ⟨hp,by linarith,by linarith [b.margin.trans_le (hc.result.width p hp)]⟩
  let B := inverse Y (F ∘ A) (Ω ∘ A) A s
  have ha := ball_subset_ball (half_le_self b.radius.pos.le) (hc.chart.maps hp)
  have hn : B p (g p z) ≠ 0 :=
    surface_ne b.pick (f.based _ ha) (fp.small hp) (fp.sectorial p hp) hs ⟨hl.trans' (by norm_num : (1:ℝ) ≤ 2),hw.2.2.le⟩
  obtain ⟨H,Δ,hH,hx,hE⟩ := e _ ha _ hn
  have hi := compose (reparametrize hH isOpen_ball hc.chart.analytic) (compose hy hg)
  refine ⟨_,_,hi,⟨⟨hz',hw⟩,hp,hx⟩,?_⟩
  rintro q y ⟨⟨hy',hw'⟩,hq,hx'⟩
  have h₁ := (advance b f hs hm h).2 q hq (g q y) ⟨hw'.2.1.le,hw'.2.2.le⟩
  rw [he q y hy'] at h₁
  exact ⟨hq,h₁.trans (hE (A q) _ hx').2⟩

end LeanLibrary.LocalExteriorLift
