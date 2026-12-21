module

public import LeanLibrary.ComplexDynamics.LocalExteriorLift.Sheets

/-! LocalExteriorLift — Log. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LocalExteriorLift

open Complex Function Set Filter Metric Topology
open LeanLibrary.CoherentPanel LeanLibrary.PetalSaturation LeanLibrary.FamilyReturn
open LeanLibrary.SignedFamily LeanLibrary.SignedOrbit LeanLibrary.LocatedReturn
open LeanLibrary.SectorReflection LeanLibrary.CriticalInverse LeanLibrary.SheetVertex
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PetalExtension LeanLibrary.LiftedFamily LeanLibrary.RotationSheets
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight
open scoped ComplexConjugate

variable {d : Profile} {l n : ℕ} {a s z w : ℂ} {B μ C δ r : ℝ}
variable {h U φ : ℂ → ℂ} {S V E : Set ℂ} {P : Prop}
variable {F G Φ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {A : ℂ → ℂ}
variable {R Y : Operator} {L : (ℂ → ℂ) → ℂ → ℂ}
open LeanLibrary.AlignedReturn LeanLibrary.LiftSeam LeanLibrary.ReturnHeights
open LeanLibrary.DigitReturn LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
variable {m : ℤ} {K : ℝ} {D : ℂ → Set ℂ}

open LeanLibrary.ExteriorCylinder
open LeanLibrary.MovingFlight
variable {p x y : ℂ} {Δ : ℂ → Set ℂ}

open LeanLibrary.SignedFatouSheet
variable {Γ : ℂ → Set ℂ} {α : ℂ → ℂ}

theorem local_log (fp : Inputs F Ω A S δ) (hp : p ∈ S) (hs : Sign s)
    (hz : z ≠ 0) :
    ∃ g Γ, Sheet g Γ ∧ z ∈ Γ p ∧ 2 ≤ (g p z).re ∧ (g p z).re ≤ 3 ∧
      ∀ q, ∀ y ∈ Γ q, project (A q) s (g q y) = y := by
  obtain ⟨w,hl,hr,he⟩ := full_representative (A p) hs hz
  obtain ⟨ha,hd⟩ := analytic_project (A p) w hs
  let f := project (A p) s
  let g := HasStrictDerivAt.localInverse f (deriv f w) w ha.hasStrictDerivAt hd
  have hg : AnalyticAt ℂ g z := he ▸ ha.analyticAt_localInverse hd
  have h₁ : g z = w := by
    rw [← he]
    exact (ha.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have h₂ : ∀ᶠ y in 𝓝 z, f (g y) = y := by
    rw [← he]
    exact ha.hasStrictDerivAt.eventually_right_inverse hd
  obtain ⟨T,ht,ho,hp'⟩ := _root_.mem_nhds_iff.mp (fixed_side fp hp s)
  obtain ⟨U,hu,hU,hz'⟩ := _root_.mem_nhds_iff.mp (h₂.and hg.eventually_analyticAt)
  refine ⟨fun _ => g,fun q => {y | q ∈ T ∧ y ∈ U},?_,⟨hp',hz'⟩,by change 2 ≤ (g z).re; rwa [h₁],
    by change (g z).re ≤ 3; rwa [h₁],?_⟩
  · constructor
    · intro q y hy
      exact (ho.prod hU).mem_nhds (show (q,y) ∈ T ×ˢ U from hy)
    · exact fun _ _ h => (hu h.2).2
    · exact fun _ _ _ => analyticAt_const
    intro q x hx y hy he
    exact (hu hx.2).1.symm.trans ((congrArg f he).trans (hu hy.2).1)
  intro q y h
  have hh : project (A q) s = f := ht h.1
  rw [hh]
  exact (hu h.2).1

theorem surface_ne (e : Pick d l μ C δ L R Y)
    (hf : Based h S) (ha : a ∈ ball (0:ℂ) δ) (ht : sector a)
    (hs : Sign s) (hw : w ∈ OrbitComparison.band (|a⁻¹.re|-C+1)) :
    surface Y h S a s w ≠ 0 := by
  obtain ⟨hn,hb⟩ := ht
  by_cases hr : 0 < a.re
  · rw [abs_of_pos hr] at hb
    rw [abs_of_nonneg (show 0 ≤ a⁻¹.re by rw [inv_re];exact div_nonneg hr.le (normSq_nonneg a))] at hw
    obtain ⟨_,_,_,x⟩ := e.data _ _ hf _ ha hn hb _ hs
    rw [surface,ite_eq_left hr]
    exact (x.panel.clear.avoids hw).1
  rw [abs_of_nonpos (le_of_not_gt hr)] at hb
  obtain ⟨_,_,_,x⟩ := e.data _ _ (mirror_based hf) (angleMirror a)
    (by simpa [angleMirror,mem_ball_zero_iff] using ha)
    (by simpa [angleMirror] using hn) (by simpa [angleMirror] using hb) _ hs
  rw [abs_of_nonpos (show a⁻¹.re ≤ 0 by rw [inv_re];exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) (normSq_nonneg a)),
      ← mirror_reciprocal] at hw
  rw [surface,ite_eq_right hr,mirror]
  exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr
    (x.panel.clear.avoids (show conj w ∈ OrbitComparison.band _ from
      ⟨by simpa [AttractingSector.target] using hw.1,by simpa using hw.2⟩)).1

end LeanLibrary.LocalExteriorLift
