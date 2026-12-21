module

public import LeanLibrary.ComplexDynamics.ExteriorCylinder.Result

/-! Moving signed coordinates of the physical return on both sectors. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SignedFatouSheet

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

theorem reflection (e : Sheet F Δ) : Sheet (reflected F) (reflectedDomain Δ) := by
  constructor
  · intro p z hz
    have hc : ContinuousAt (fun q : ℂ × ℂ => (conj q.1,conj q.2)) (p,z) :=
      (continuous_conj.continuousAt.comp continuousAt_fst).prodMk_nhds
        (continuous_conj.continuousAt.comp continuousAt_snd)
    exact hc.eventually (e.domain _ _ (show conj z ∈ Δ (conj p) from hz))
  · intro p z hz
    have hh := (e.horizontal (conj p) (conj z) hz).star_star
    change AnalyticAt ℂ (reflected F p) (conj (conj z)) at hh
    simpa only [starRingEnd_self_apply] using hh
  · intro p z hz
    have hh := (e.vertical (conj p) (conj z) hz).star_star
    change AnalyticAt ℂ (fun q => reflected F q z) (conj (conj p)) at hh
    simpa only [starRingEnd_self_apply] using hh
  intro p x hx y hy he
  exact (starRingEnd ℂ).injective (e.injective (conj p)
    (show conj x ∈ Δ (conj p) from hx) hy ((starRingEnd ℂ).injective he))

def strip (A : ℂ → ℂ) (S : Set ℂ) (C : ℝ) (p : ℂ) :=
  {z : ℂ | p ∈ S ∧ 1 < z.re ∧ z.re < |(A p)⁻¹.re|-C+1}

def inverse (Y : Operator) (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ) (A : ℂ → ℂ) (s : ℂ) :=
  fun p => surface Y (F p) (Ω p) (A p) s

theorem on_right (e : Pick d l μ C δ L R Y)
    (fp : Inputs F Ω A S δ) (rp : Right A S) (hs : Sign s) :
    Sheet (inverse Y F Ω A s) (strip A S C) := by
  have he : strip A S C = interiorBand A S C := by
    funext p
    ext z
    by_cases hp : p ∈ S
    · have h : 0 ≤ (A p)⁻¹.re := by
        rw [inv_re]
        exact div_nonneg ((abs_nonneg _).trans (rp p hp)) (normSq_nonneg _)
      simp only [strip,interiorBand,abs_of_nonneg h]
    simp [strip,interiorBand,hp]
  rw [he]
  have hi (p) (hp : p ∈ S) : inverse Y F Ω A s p = Y (F p) (Ω p) (A p) s :=
    ite_eq_left (SectorAtlas.positive (fp.sectorial _ hp).1 (rp p hp))
  have g := e.sheet fp rp hs
  refine ⟨g.domain,?_,?_,?_⟩
  · intro p z hz
    rw [hi p hz.1]
    exact g.horizontal _ _ hz
  · intro p z hz
    apply (g.vertical p z hz).congr
    filter_upwards [fp.domain.mem_nhds hz.1] with q hq
    rw [hi q hq]
  intro p x hx y hy he
  rw [hi p hx.1] at he
  exact g.injective _ hx hy he

end LeanLibrary.SignedFatouSheet
