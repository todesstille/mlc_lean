module

public import LeanLibrary.ComplexDynamics.CoherentPanel.Motion

/-! CoherentPanel — Sheet. -/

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

def interiorBand (A : ℂ → ℂ) (S : Set ℂ) (C : ℝ) (p : ℂ) :=
  {z : ℂ | p ∈ S ∧ 1 < z.re ∧ z.re < (A p)⁻¹.re-C+1}

theorem width_cont (fp : Inputs F Ω A S δ) (C : ℝ) {p : ℂ} (hp : p ∈ S) :
    ContinuousAt (fun q => (A q)⁻¹.re-C+1) p :=
  ((Complex.continuous_re.continuousAt.comp
    ((fp.angle p hp).continuousAt.inv₀ (fp.sectorial p hp).1)).sub continuousAt_const).add
      continuousAt_const

theorem Pick.sheet (e : Pick d l μ C δ L R Y)
    (fp : Inputs F Ω A S δ) (rp : Right A S) (hs : Sign s) :
    Sheet (fun p => Y (F p) (Ω p) (A p) s) (interiorBand A S C) := by
  have hc {p : ℂ} (hp : p ∈ S) := width_cont fp C hp
  have incl (p) (z) (hz : z ∈ interiorBand A S C p) :
      z ∈ band ((A p)⁻¹.re-C+1) := ⟨hz.2.1.le,hz.2.2.le⟩
  have pan (p) (hp : p ∈ S) :
      Panel (F p) (Ω p) (A p) s l ((A p)⁻¹.re-C)
        (Y (F p) (Ω p) (A p) s) (R (F p) (Ω p) (A p) s) := by
    obtain ⟨_,_,_,x⟩ := e.data _ _ (fp.based _ hp) _ (fp.small hp)
      (fp.sectorial _ hp).1 (rp _ hp) _ hs
    exact x.panel
  constructor
  · intro p z hz
    obtain ⟨p',hz₁,hz₂⟩ := hz
    have hz' : ContinuousAt (fun q : ℂ × ℂ => q.2.re) (p,z) :=
      Complex.continuous_re.continuousAt.comp continuousAt_snd
    have hl := (hc p').comp (f := Prod.fst) (continuousAt_fst (p := (p,z)))
    filter_upwards [(continuousAt_fst (p := (p,z))).eventually (fp.domain.eventually_mem p'),hz'.eventually (lt_mem_nhds hz₁),
      hz'.eventually_lt hl hz₂] with q hq h₁ h₂
    exact ⟨hq,h₁,h₂⟩
  · intro p z hz
    exact (pan p hz.1).clear.analytic _ (incl _ _ hz)
  · intro p z hz
    let T := {q ∈ S | z.re < (A q)⁻¹.re-C+1}
    have ht : IsOpen T := by
      apply isOpen_iff_mem_nhds.mpr
      intro q hq
      exact inter_mem (fp.domain.mem_nhds hq.1) ((hc hq.1).eventually (lt_mem_nhds hq.2))
    have fp' : Inputs F Ω A T δ :=
      ⟨ht,fun _ h => fp.based _ h.1,fp.analytic.mono fun _ h => ⟨h.1.1,h.2⟩,
       fp.angle.mono fun _ h => h.1,fun _ h => fp.small h.1,fun _ h => fp.sectorial _ h.1⟩
    exact (e.motion fp' (fun _ h => rp _ h.1) hs
      (B := z.re) (fun _ h => h.2.le)).slice z ⟨hz.2.1.le,le_rfl⟩ p ⟨hz.1,hz.2.2⟩
  intro p x hx y hy he
  exact (pan p hx.1).clear.univalent (incl _ _ hx) (incl _ _ hy) he

end LeanLibrary.CoherentPanel
