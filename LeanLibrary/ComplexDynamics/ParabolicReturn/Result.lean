module

public import LeanLibrary.ComplexDynamics.ParabolicReturn.Diagram

/-! Both normalized parabolic returns on one common pair of Fatou coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicReturn

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.ReturnOrder LeanLibrary.CylinderChart LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

theorem Normalized.regular (h : Normalized φ) (hz : z ∈ collar) : deriv φ z ≠ 0 :=
  (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (h.analytic z hz)).mp
    ⟨_,collar_open.mem_nhds hz,h.injective⟩

theorem Normalized.open_image (h : Normalized φ) : IsOpen (φ '' collar) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  exact regular_image (collar_open.mem_nhds hz) (h.analytic _ hz) (h.regular hz)

theorem Normalized.return_formula (h : Normalized φ) (hz : z ∈ collar) :
    AnalyticAt ℂ (restriction φ) (φ z) ∧
      deriv (restriction φ) (φ z) * deriv φ z = (1+z)*(1+3*z) := by
  obtain ⟨ha,he⟩ := model_deriv z
  rw [← he]
  apply transfer_model (h.analytic z hz) (h.regular hz) ha
  filter_upwards [collar_open.mem_nhds hz] with _ hx using h.equation hx

theorem Normalized.return_analytic (h : Normalized φ) :
    AnalyticOnNhd ℂ (restriction φ) (φ '' collar) := by
  rintro _ ⟨z,hz,rfl⟩
  exact (h.return_formula hz).1

/-- All base maps, including the quadratic, and both marked ends.
The physical source S is fixed before the coordinates are chosen. -/
theorem parabolic_returns (hf : Based f S) :
    ∃ A j g G H Ψ, Charts f S A j g G H ∧ Repelling f g Ψ ∧
      ∀ s : ℂ, Sign s → ∃ a φ, Realizes f S j g G H Ψ s a φ ∧
        restriction φ ∈ analyticClass ∧ AnalyticOnNhd ℂ (restriction φ) (φ '' collar) ∧
        restriction φ 0 = 0 ∧ deriv (restriction φ) 0 = 1 := by
  obtain ⟨A,j,g,G,H,Ψ,d,hr⟩ := closed_blocks hf
  refine ⟨A,j,g,G,H,Ψ,d,hr,fun s hs => ?_⟩
  have hh := realizes d hr hs
  exact ⟨_,_,hh,hh.normal.class_mem,hh.normal.return_analytic,hh.normal.fixed⟩

theorem base_returns (hf : f ∈ baseClass) :
    ∃ S A j g G H Ψ, Based f S ∧ Charts f S A j g G H ∧ Repelling f g Ψ ∧
      ∀ s : ℂ, Sign s → ∃ a φ, Realizes f S j g G H Ψ s a φ := by
  obtain ⟨S,hS⟩ : ∃ S, Based f S := by
    rcases hf with he|⟨φ,hφ,he⟩
    · exact ⟨_,Or.inl ⟨he,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨φ,⟨hφ,he⟩,rfl⟩⟩
  obtain ⟨A,j,g,G,H,Ψ,d,hr⟩ := closed_blocks hS
  exact ⟨_,_,_,_,_,_,_,hS,d,hr,fun _ hs => ⟨_,_,realizes d hr hs⟩⟩

end LeanLibrary.ParabolicReturn
