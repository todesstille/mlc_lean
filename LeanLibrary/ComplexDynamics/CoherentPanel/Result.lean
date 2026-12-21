module

public import LeanLibrary.ComplexDynamics.CoherentPanel.Sheet

/-! CoherentPanel — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CoherentPanel

open Complex Function Set Filter Metric Topology
open LeanLibrary.CommonPetal LeanLibrary.FamilyReturn LeanLibrary.NormalizedTransit
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorAtlas
open LeanLibrary.MarkedAtlas LeanLibrary.OrbitComparison LeanLibrary.LiftPassage
open LeanLibrary.MarkedCut LeanLibrary.PetalSaturation

variable {d : Profile} {l N m : ℕ} {a s t v u w : ℂ} {B μ C δ : ℝ}
variable {h Z U W φ ψ : ℂ → ℂ} {S V : Set ℂ}
variable {F : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {A : ℂ → ℂ}
variable {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.MovingFlight

theorem Pick.descend {E : Set ℂ} {P : Prop} (e : Pick d l μ C δ L R Y)
    (hf : Based h S) (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re)
    (hs : Sign s) (hμ : 2 < μ)
    (hx : Exterior (NearParabolicFamily.twist h (LogarithmicRotation.turn a))
      (PetalExtension.source S a) E P) :
    let b := LocatedReturn.angle h a s
    let U := Y h S a s
    let φ := R h S a s
    Exterior (CylinderGerm.renorm φ b) (CylinderGerm.region φ b) (imageSet U s E) P ∧
      ∀ w ∈ band (a⁻¹.re-C+1),
        InouShishikuraDomain.criticalValue * AlignedReturn.cylinder s w ∈ imageSet U s E
          ↔ U w ∈ E := by
  obtain ⟨_,_,_,x⟩ := e.data _ _ hf _ ha hn hr _ hs
  exact hx.next hf hs x.panel (hμ.trans_le (e.setup.supply h S hf a ha hn hr).2.1)

/-- The choice is made once before the input family, parameter range or
sign. The control is uniform with no unit-window restriction. -/
theorem coherent :
    ∃ C > 0, ∀ᶠ l : ℕ in atTop, ∀ μ : ℝ, ∃ δ > 0, ∃ d L R Y, Pick d l μ C δ L R Y := by
  obtain ⟨C,hC,h⟩ := CommonPetal.schemes
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl μ
  obtain ⟨δ,hδ,d,b⟩ := hl μ
  exact ⟨δ,hδ,d,pick b⟩

end LeanLibrary.CoherentPanel
