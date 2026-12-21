module

public import LeanLibrary.ComplexDynamics.SheetPacking.Narrow

/-! SheetPacking — NarrowSum. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetPacking






open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.StabilizedBranches
open LeanLibrary.ExteriorSheets LeanLibrary.SheetGerms LeanLibrary.BinarySheetShift
open LeanLibrary.OrderedExteriorLift LeanLibrary.HalfPlaneSheets
variable {e M x y w z : ℂ} {p m n : ℕ} {V : ℂ → ℂ} {K : Set ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (A : Atlas e p M V (seriesAt e))

open LeanLibrary.PeriodIntegrals

theorem packed (h : Narrow K) : Separate M (fun d => A.map d '' K) := by
  rintro d f z k ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hd := (A.full d).sheet.hit x (h.inside hx)
  have hf := (A.full f).sheet.hit y (h.inside hy)
  obtain ⟨j,h₁,h₂⟩ := (((tendsto_add_atTop_nat (-k.1).toNat).eventually hd).and
    ((tendsto_add_atTop_nat k.1.toNat).eventually hf)).exists
  have hk : ((j+k.1.toNat:ℕ):ℤ)-((j+(-k.1).toNat:ℕ):ℤ) = k.1 := by omega
  have ha := PanelSeparation.shift_eval (v:=V) he.symm hk
  rw [ha] at h₁
  obtain ⟨ht,rfl⟩ := unique A h hx hy h₁ h₂
  obtain ⟨hu,hv⟩ := PanelSeparation.compare_clocks (d:=d) (f:=f)
    (n:=j+(-k.1).toNat) (l:=j+k.1.toNat) ht A.positive
  have hz : k.1 = 0 := by omega
  rw [shift,hz,Int.cast_zero,zero_mul,zero_add] at he
  obtain ⟨hh,hi⟩ := PanelSeparation.same A (h.inside hx) hu he.symm
  exact ⟨hh,Prod.ext hz hi⟩

theorem image_compact (hk : IsCompact K) (hp : K ⊆ half) (d : 𝓕) :
    IsCompact (A.map d '' K) :=
  hk.image_of_continuousOn ((A.full d).sheet.analytic.continuousOn.mono hp)

theorem narrow_sum {g : ℂ → ℂ} (hg : LocallyIntegrable g) (hr : Repeats M g)
    (hk : IsCompact K) (h : Narrow K) :
    Summable (fun d => ∫ z in A.map d '' K, g z) := by
  let _ : Countable 𝓕 := ExteriorSheets.countable A.chart A.critical A.linear rfl
  have hp := packed A h
  have ht := TileMeans.local_on hg (TileMeans.tile_bounded M)
  have he (d : 𝓕) := image_compact A hk h.inside d
  have hs : IntegrableOn g (⋃ d : 𝓕, PeriodIntegrals.sheet M (A.map d '' K)) :=
    ht.mono_set (iUnion_subset fun _ _ hz => (mem_sheet.mp hz).1)
  have hu := hasSum_integral_iUnion (fun d => measurable_sheet (he d).measurableSet M)
    (disjoint_sheet hp) hs
  have hh (d : 𝓕) := integrate_sheet hp (SheetAddresses.expanding A) hr ht
    (he d).measurableSet (hg.integrableOn_isCompact (he d))
  exact hu.summable.congr (fun d => hh d)

end LeanLibrary.SheetPacking
