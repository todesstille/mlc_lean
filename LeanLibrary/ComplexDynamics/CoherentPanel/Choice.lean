module

public import LeanLibrary.ComplexDynamics.CoherentPanel.Identity

/-! CoherentPanel — Choice. -/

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

structure Pick (d : Profile) (l : ℕ) (μ C δ : ℝ)
    (L : (ℂ → ℂ) → ℂ → ℂ) (R Y : Operator) : Prop where
  setup : Scheme d l μ C δ
  label : ∀ h ∈ NearParabolicFamily.baseClass, PetalMotion.Label h (L h)
  data : ∀ h S, Based h S → ∀ a ∈ ball (0:ℂ) δ, a ≠ 0 → |a.im| ≤ a.re →
    ∀ s, Sign s → ∃ N t, Fits d.C a N ∧
      Prepared d h S a s l (a⁻¹.re-C) N t (L h) (Y h S a s) (R h S a s)

theorem pick (b : Scheme d l μ C δ) : ∃ L R Y, Pick d l μ C δ L R Y := by
  choose! L hL using fun h (hf : h ∈ NearParabolicFamily.baseClass) => PetalMotion.labels hf
  have avail (h S) (hf : Based h S) (a) (ha : a ∈ ball (0:ℂ) δ)
      (hn : a ≠ 0) (hr : |a.im| ≤ a.re) (s) (hs : Sign s) :
      ∃ U φ N t, Fits d.C a N ∧ Prepared d h S a s l (a⁻¹.re-C) N t (L h) U φ := by
    obtain ⟨_,_,⟨N,hN⟩,hp⟩ := b.supply h S hf a ha hn hr
    obtain ⟨t,U,φ,hx⟩ := (hp N hN).2 _ (hL h hf.base) s hs
    exact ⟨U,φ,N,t,hN,hx⟩
  choose! Y R hy using avail
  exact ⟨L,R,Y,b,hL,hy⟩

theorem Pick.right (e : Pick d l μ C δ L R Y) : RightOperator R l μ C δ := by
  constructor
  · intro h S hf a ha hn hr s hs
    obtain ⟨_,_,_,x⟩ := e.data _ _ hf _ ha hn hr _ hs
    exact ⟨(e.setup.supply h S hf a ha hn hr).2.1,x.produced.2.1⟩
  · intro F Ω A S fp rp s hs
    refine selection e.setup.program fp rp hs ?_
    intro p hp
    obtain ⟨i,t,hi,x⟩ := e.data _ _ (fp.based _ hp) _ (fp.small hp)
      (fp.sectorial _ hp).1 (rp _ hp) _ hs
    exact ⟨i,t,hi,x.produced⟩
  intro h S V hf hv a ha hn hr s hs
  obtain ⟨_,_,hN,x⟩ := e.data _ _ hf _ ha hn hr _ hs
  obtain ⟨_,_,hm,y⟩ := e.data _ _ hv _ ha hn hr _ hs
  exact unique_on_collar e.setup.program hf ha hn hr hs hN hm x.produced y.produced

theorem Pick.agree (e : Pick d l μ C δ L R Y) (hf : Based h S) (hg : Based h V)
    (ha : a ∈ ball (0:ℂ) δ) (hn : a ≠ 0) (hr : |a.im| ≤ a.re)
    (hs : Sign s) (hu : Sign u) :
    EqOn (Y h S a s) (Y h V a u) (band (a⁻¹.re-C+1)) := by
  obtain ⟨_,_,_,x⟩ := e.data _ _ hf _ ha hn hr _ hs
  obtain ⟨_,_,_,y⟩ := e.data _ _ hg _ ha hn hr _ hu
  exact inverse_eq e.setup hf ha hn hr x y

end LeanLibrary.CoherentPanel
