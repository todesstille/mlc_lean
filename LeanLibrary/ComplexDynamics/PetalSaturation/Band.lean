module

public import LeanLibrary.ComplexDynamics.PetalSaturation.Panel

/-! PetalSaturation — Band. -/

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

/-- The extra unit on the moving strip matters when a chart crosses
the boundary of the closed fundamental section. -/
theorem whole_band {p : PetalData (twist f (turn a)) (source V a)}
    (hh : Based f V) (hs : Sign s) (hd : Panel f V a s l B U φ)
    (hB : 2 < B) (hp : p.width = B) (hu : ∀ w : ℂ, 1 ≤ w.re → p.inv w = U w)
    (h : Saturated (twist f (turn a)) (source V a) E)
    (hw : w ∈ OrbitComparison.band (B+1)) :
    criticalValue * cylinder s w ∈ projected p s E ↔ U w ∈ E := by
  have middle (z : ℂ) (hl : 1 ≤ z.re) (hr : z.re < B) :
      criticalValue * cylinder s z ∈ projected p s E ↔ U z ∈ E := by
    have hz : z ∈ band p.width := ⟨zero_lt_one.trans_le hl, hp.symm ▸ hr⟩
    rw [← read_inv hz,← hu z hl]
    exact h.mem hs (p.covers hz)
  have step (z : ℂ) (hz : z ∈ OrbitComparison.band (B+1)) (hz' : z+1 ∈ OrbitComparison.band (B+1)) :
      U (z+1) ∈ E ↔ U z ∈ E := by
    rw [← (hd.clear.abel z hz _ hz').mpr rfl]
    apply h
    apply hh.contains
    rw [mem_ball,dist_zero_right]
    exact (hd.clear.small z hz).trans_lt (by norm_num)
  have per (z : ℂ) : cylinder s (z+1) = cylinder s z := by
    simpa only [Int.cast_one] using ModelCollar.integer_period hs z 1
  have back (z : ℂ) (hz : z ∈ OrbitComparison.band (B+1)) (h₁ : B ≤ z.re)
      (hm : criticalValue * cylinder s (z-1) ∈ projected p s E ↔ U (z-1) ∈ E) :
      criticalValue * cylinder s z ∈ projected p s E ↔ U z ∈ E := by
    have hz' : z-1 ∈ OrbitComparison.band (B+1) := by
      change 1 ≤ (z-1).re ∧ (z-1).re ≤ B+1
      rw [sub_re,one_re];constructor <;> linarith [hz.2]
    have h' := hm.trans (step _ hz' (by rwa [sub_add_cancel])).symm
    rw [← per (z-1),sub_add_cancel] at h'
    exact h'
  by_cases ht : w.re < B
  · exact middle w hw.1 ht
  apply back w hw (le_of_not_gt ht)
  have hl : 1 ≤ (w-1).re := by rw [sub_re,one_re];linarith
  have hr : (w-1).re ≤ B := by rw [sub_re,one_re];linarith [hw.2]
  rcases hr.lt_or_eq with hr'|hr'
  · exact middle _ hl hr'
  apply back _ ⟨hl,by linarith⟩ hr'.ge
  apply middle <;> rw [sub_re,one_re] <;> linarith

end LeanLibrary.PetalSaturation
