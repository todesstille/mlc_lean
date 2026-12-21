module

public import LeanLibrary.ComplexDynamics.PetalSaturation.Fiber

/-! PetalSaturation — Descent. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalSaturation

open Complex Function Set Filter Metric Topology
open LeanLibrary.InouShishikura LeanLibrary.FatouStrip LeanLibrary.CylinderGerm
open LeanLibrary.CylinderOrbit LeanLibrary.PetalProjection LeanLibrary.CylinderProjection
open LeanLibrary.LogarithmicRotation LeanLibrary.CubicLog

variable {x y s b : ℂ} {f F φ : ℂ → ℂ} {V E S : Set ℂ} {l n : ℕ}
variable {p : PetalData f V}
open LeanLibrary.SheetVertex LeanLibrary.InouShishikuraDomain

theorem section_of_ne (hs : Sign s) (hw : 2 < p.width) (hx : x ≠ 0) :
    ∃ u, sectionPoint p u ∧ CylinderGerm.read p s u = x := by
  obtain ⟨w,hw',he⟩ := ModelCollar.fundamental hs hx
  have hb : w ∈ band p.width :=
    ⟨lt_of_lt_of_le zero_lt_one hw'.1,hw'.2.trans_lt hw⟩
  refine ⟨p.inv w,⟨p.covers hb,by rwa [p.right hb]⟩,?_⟩
  rwa [read_inv hb,← mark_square hs]

theorem Saturated.descend (h : Saturated f V E) (hs : Sign s)
    (hw : 2 < p.width) (ht : HasSteps p s F S l) (h0 : F 0 = 0) :
    Saturated F S (projected p s E) := by
  intro x hx
  by_cases hn : x = 0
  · rw [hn,h0]
  obtain ⟨u,hu,heu⟩ := section_of_ne hs hw hn
  obtain ⟨y,hy,hey,ht'⟩ := ht x hx hn
  obtain ⟨n,d⟩ := ht' u hu heu
  rw [← hey,← heu,h.mem hs hy.1,h.mem hs hu.1]
  exact h.travel d.path

theorem descend_output (d : Output p s b l φ) (h : Saturated f V E) (hw : 2 < p.width) :
    Saturated (CylinderGerm.renorm φ b) (CylinderGerm.region φ b) (projected p s E) ∧
    (criticalValue ∈ projected p s E ↔ criticalValue ∈ E) :=
  ⟨h.descend d.sign hw d.steps d.fixed,h.critical p d.sign⟩

end LeanLibrary.PetalSaturation
