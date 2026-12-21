module

public import LeanLibrary.ComplexDynamics.CoherentPanel.Choice

/-! CoherentPanel — Motion. -/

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

theorem Pick.local_slice (e : Pick d l μ C δ L R Y)
    (fp : Inputs F Ω A S δ) (rp : Right A S) (hs : Sign s)
    (hB : ∀ p ∈ S, B ≤ (A p)⁻¹.re-C+1) (hw : w ∈ band B) (N : ℕ) :
    AnalyticOnNhd ℂ (fun p => Y (F p) (Ω p) (A p) s w) (piece A S d.C N) := by
  let T := piece A S d.C N
  have hb : PetalMotion.Base F T :=
    ⟨fp.piece_open _ _,fun _ hp => (fp.based _ hp.1).base,fp.analytic.mono fun _ h => ⟨h.1.1,h.2⟩⟩
  have hL (p) (hp : p ∈ T) := e.label (F p) (hb.base p hp)
  have he (p) (hp : p ∈ T) :=
    ((e.setup.supply _ _ (fp.based p hp.1) _ (fp.small hp.1) (fp.sectorial p hp.1).1
      (rp p hp.1)).2.2.2 N hp.2).2 _ (hL p hp) s hs
  choose! t E G ht using he
  have hm := moving_piece e.setup.program fp rp N
  have ht' : ∀ p ∈ T, CriticalTransit.Mark (F p) (A p)
      (MovingMark.coordinates F A d.R N p) N d.J (t p) :=
    fun p hp => (ht p hp).produced.1
  have ha := PetalMotion.moving_transport (E := E) hb hL hm ht'
    (fun p hp => shorten (ht p hp).transport (hB p hp.1)) hw
  intro p hp
  apply (ha p hp).congr
  filter_upwards [hb.domain.mem_nhds hp] with q hq
  have hf := fp.based _ hq.1
  have hq' := fp.small hq.1
  have hn := (fp.sectorial _ hq.1).1
  have hr := rp _ hq.1
  obtain ⟨_,_,_,x⟩ := e.data _ _ hf _ hq' hn hr _ hs
  exact inverse_eq e.setup hf hq' hn hr (ht q hq) x (show w ∈ band _ from
    ⟨hw.1,hw.2.trans (hB _ hq.1)⟩)

/-- The integer used in the construction can change arbitrarily often.
A single choice of inverse and normalizer works on the entire parameter set. -/
theorem Pick.motion (e : Pick d l μ C δ L R Y)
    (fp : Inputs F Ω A S δ) (rp : Right A S) (hs : Sign s)
    (hB : ∀ p ∈ S, B ≤ (A p)⁻¹.re-C+1) :
    Motion F Ω A S s l C B (fun p => Y (F p) (Ω p) (A p) s)
      (fun p => R (F p) (Ω p) (A p) s) := by
  obtain ⟨hg,ha⟩ := e.right.holomorphic fp rp s hs
  refine ⟨hg,ha,hB,?_,?_⟩
  · intro p hp
    obtain ⟨_,_,_,x⟩ := e.data _ _ (fp.based _ hp) _ (fp.small hp)
      (fp.sectorial _ hp).1 (rp _ hp) _ hs
    exact x.panel
  intro w hw p hp
  obtain ⟨N,hN⟩ := (at_parameter e.setup.program fp rp hp).2.2.1
  exact e.local_slice fp rp hs hB hw N p ⟨hp,hN⟩

end LeanLibrary.CoherentPanel
