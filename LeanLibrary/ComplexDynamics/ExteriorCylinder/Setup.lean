module

public import LeanLibrary.ComplexDynamics.ExteriorCylinder.Signed

public import LeanLibrary.ComplexDynamics.RotationSheets.Result
public import LeanLibrary.ComplexDynamics.ParameterHeight.Result

/-! ExteriorCylinder — Setup. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorCylinder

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

/-- The selected inverse and the selected dynamical operator are used
together. An input may be anywhere on the full physical source. -/
structure Settings (d : Profile) (L : (ℂ → ℂ) → ℂ → ℂ) (R Y : Operator)
    (l : ℕ) (μ C δ r K : ℝ) : Prop where
  pick : Pick d l μ C δ L R Y
  margin : 2 < μ
  radius : SmallAngles r
  fits : r/2 ≤ δ
  window : ball (0:ℂ) (r/2) ⊆ turn ⁻¹' FixedPointSplitting.window
  large : 2 ≤ K
  room : 1+1/targetR r ≤ K
  digit : ∀ m : ℤ, K < |(m:ℝ)| → Large r m

def newFamily (R : Operator) (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ) (A : ℂ → ℂ) (s : ℂ) :=
  fun p => SignedFamily.base R (F (A p)) (Ω (A p)) (A p) s

def normFamily (R : Operator) (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ) (A : ℂ → ℂ) (s : ℂ) :=
  fun p => coordinate R (F (A p)) (Ω (A p)) (A p) s

def newSet (Y : Operator) (F : ℂ → ℂ → ℂ) (Ω : ℂ → Set ℂ) (A : ℂ → ℂ)
    (s : ℂ) (D : ℂ → Set ℂ) :=
  fun p => output Y (F (A p)) (Ω (A p)) (A p) s (D (A p))

theorem Settings.step (b : Settings d L R Y l μ C δ r K)
    (f : DiskFamily F Ω r) (hs : Sign s) (hm : K < |(m:ℝ)|) :
    let A := parameter F r s m
    DigitReturn.Step F Ω r s m (newFamily R F Ω A s) (normFamily R F Ω A s) l μ C := by
  intro A
  have hc := change b.radius f.holomorphic hs (b.digit m hm)
  have e := SignedFamily.signed b.pick.right
    (hc.inputs b.radius f.holomorphic f.based b.fits)
    (fun _ hv => b.window (hc.maps hv)) hs
  exact ⟨hs,b.digit m hm,hc,recenter hc e⟩

theorem Settings.operates (b : Settings d L R Y l μ C δ r K) :
    RotationTree.Setup C l μ r K :=
  ⟨⟨b.radius,by linarith [b.large],fun _ _ f _ hs _ hm =>
    ⟨_,_,b.step f hs hm⟩⟩,b.large,b.room⟩

end LeanLibrary.ExteriorCylinder
