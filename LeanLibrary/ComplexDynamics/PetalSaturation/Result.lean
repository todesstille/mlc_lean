module

public import LeanLibrary.ComplexDynamics.PetalSaturation.Band

/-! PetalSaturation — Result. -/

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
open LeanLibrary.NearParabolicFamily LeanLibrary.PetalExtension LeanLibrary.CriticalInverse
open LeanLibrary.LocatedReturn LeanLibrary.AlignedReturn LeanLibrary.CommonPetal
variable {U : ℂ → ℂ} {a w : ℂ} {B : ℝ}

/-- The descended set only uses the moving inverse on the closed unit strip. -/
def imageSet (U : ℂ → ℂ) (s : ℂ) (E : Set ℂ) : Set ℂ :=
  {z | ∃ w ∈ CubicLog.strip, criticalValue * cylinder s w = z ∧ U w ∈ E}

theorem image_eq {p : PetalData (twist f (turn a)) (source V a)}
    (hs : Sign s) (hw : 2 < p.width) (hu : ∀ w : ℂ, 1 ≤ w.re → p.inv w = U w)
    (h : Saturated (twist f (turn a)) (source V a) E) :
    imageSet U s E = projected p s E := by
  ext x
  constructor
  · rintro ⟨w,hw',rfl,hE⟩
    have hz : w ∈ band p.width := ⟨zero_lt_one.trans_le hw'.1,hw'.2.trans_lt hw⟩
    rwa [← read_inv hz,h.mem hs (p.covers hz),hu w hw'.1]
  intro hx
  have hn : x ≠ 0 := by
    obtain ⟨y,_,rfl⟩ := hx
    exact mul_ne_zero (by norm_num [criticalValue] : criticalValue ≠ 0) (Complex.exp_ne_zero _)
  obtain ⟨w,hw',he⟩ := ModelCollar.fundamental hs hn
  rw [mark_square hs] at he
  refine ⟨w,hw',he,?_⟩
  have hz : w ∈ band p.width := ⟨zero_lt_one.trans_le hw'.1,hw'.2.trans_lt hw⟩
  rwa [← he,← read_inv hz,h.mem hs (p.covers hz),hu w hw'.1] at hx

/-- The proposition records the *original* parameter, even many levels up. -/
structure Exterior (f : ℂ → ℂ) (V E : Set ℂ) (P : Prop) : Prop where
  opens : IsOpen E
  inv : Saturated f V E
  mark : criticalValue ∈ E ↔ P

variable {P : Prop}

theorem Exterior.restrict (h : Exterior f V E P) (hS : S ⊆ V) :
    Exterior f S E P :=
  ⟨h.opens, fun _ hx => h.inv _ (hS hx), h.mark⟩

theorem Exterior.next (h : Exterior (twist f (turn a)) (source V a) E P)
    (hh : Based f V) (hs : Sign s) (hd : Panel f V a s l B U φ) (hB : 2 < B) :
    Exterior (renorm φ (angle f a s)) (region φ (angle f a s)) (imageSet U s E) P ∧
    ∀ w ∈ OrbitComparison.band (B+1),
      criticalValue * cylinder s w ∈ imageSet U s E ↔ U w ∈ E := by
  obtain ⟨p,hp,hu,d⟩ := signed_panel hh hs hd
  have hw : 2 < p.width := hp.symm ▸ hB
  obtain ⟨hi,hc⟩ := descend_output d h.inv hw
  rw [image_eq hs hw hu h.inv]
  exact ⟨⟨open_projected p hs h.opens,hi,hc.trans h.mark⟩,
    fun _ hw' => whole_band hh hs hd hB hp hu h.inv hw'⟩

end LeanLibrary.PetalSaturation
