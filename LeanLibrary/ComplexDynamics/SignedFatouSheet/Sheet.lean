module

public import LeanLibrary.ComplexDynamics.SignedFatouSheet.Reflection

/-! SignedFatouSheet — Sheet. -/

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

theorem on_left (e : Pick d l μ C δ L R Y)
    (fp : Inputs F Ω A S δ) (lp : Left A S) (hs : Sign s) :
    Sheet (inverse Y F Ω A s) (strip A S C) := by
  have g := reflection (on_right e (reflect_input fp) (reflected_right lp) hs)
  let W := inverse Y (reflected F) (reflectedDomain Ω) (reflectedAngle A) s
  have he : reflectedDomain (strip (reflectedAngle A) (reflectSet S) C) = strip A S C := by
    funext p
    ext z
    simp only [reflectedDomain,strip,reflectedAngle,reflectSet,mem_ofPred_eq,
      starRingEnd_self_apply,conj_re,mirror_reciprocal,abs_neg]
  rw [he] at g
  have hi (p) (hp : p ∈ S) : inverse Y F Ω A s p = reflected W p := by
    have hh : ¬ 0 < (A p).re := by linarith [lp p hp,abs_nonneg (A p).im]
    have hm : 0 < (angleMirror (A p)).re := by
      exact SectorAtlas.positive (by simpa [angleMirror] using (fp.sectorial p hp).1)
        (by simpa [angleMirror] using lp p hp)
    simp only [inverse,surface,ite_eq_right hh,opposite,reflected,W,reflectedAngle,
      reflectedDomain,starRingEnd_self_apply,ite_eq_left hm]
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

theorem signed_sheet (e : Pick d l μ C δ L R Y)
    (fp : Inputs F Ω A S δ) (hs : Sign s) :
    Sheet (inverse Y F Ω A s) (strip A S C) := by
  have localize (p) (hp : p ∈ S) :
      ∃ V, p ∈ V ∧ V ⊆ S ∧ Sheet (inverse Y F Ω A s) (strip A V C) := by
    obtain ⟨V,hv,hp',hV,hd⟩ := sign_pieces fp hp
    have fq := restrict_input fp hv hV
    exact ⟨V,hp',hV,hd.elim (fun h => on_right e fq h hs) (fun h => on_left e fq h hs)⟩
  constructor
  · intro p z hz
    obtain ⟨V,hp,hV,g⟩ := localize p hz.1
    filter_upwards [g.domain p z ⟨hp,hz.2⟩] with q hq
    exact ⟨hV hq.1,hq.2⟩
  · intro p z hz
    obtain ⟨V,hp,_,g⟩ := localize p hz.1
    exact g.horizontal p z ⟨hp,hz.2⟩
  · intro p z hz
    obtain ⟨V,hp,_,g⟩ := localize p hz.1
    exact g.vertical p z ⟨hp,hz.2⟩
  intro p x hx y hy h
  obtain ⟨V,hp,_,g⟩ := localize p hx.1
  exact g.injective p ⟨hp,hx.2⟩ ⟨hp,hy.2⟩ h

end LeanLibrary.SignedFatouSheet
