module

public import LeanLibrary.ComplexDynamics.SlopeReindexing.Splice

/-! SlopeReindexing — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SlopeReindexing










open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.ExteriorSheets LeanLibrary.BinarySheetShift
open LeanLibrary.DynamicalRays
variable {e M β : ℂ} {p n m : ℕ} {V : ℂ → ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (A : Atlas e p M V (seriesAt e)) (b : Bool)

theorem bijective (hl : Lands (seriesAt e) 1 β) (hne : A.origin ≠ β) :
    Bijective (fun z : 𝓕 × ℕ => splice A b z.1 z.2) := by
  constructor
  · intro x y he
    obtain ⟨hd,hn⟩ := unique A b he
    exact Prod.ext hd hn
  · intro d
    obtain ⟨n,hn⟩ := SheetAddresses.changes A hl hne d b
    obtain ⟨f,m,hm⟩ := reached A b d hn
    exact ⟨(f,m),hm⟩

def slopes (hl : Lands (seriesAt e) 1 β) (hne : A.origin ≠ β) : 𝓕 × ℕ ≃ 𝓕 :=
  Equiv.ofBijective _ (bijective A b hl hne)

theorem slopes_apply (hl : Lands (seriesAt e) 1 β) (hne : A.origin ≠ β)
    (d : 𝓕) (n : ℕ) :
    slopes A b hl hne (d,n) = splice A b d n := rfl

end LeanLibrary.SlopeReindexing
