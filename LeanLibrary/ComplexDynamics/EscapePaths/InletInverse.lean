module

public import LeanLibrary.ComplexDynamics.EscapePaths.InletImage

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}


variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains
open LeanLibrary.PhysicalDiskTower LeanLibrary.FixedCopyStart LeanLibrary.LiftedFamily
variable {d : ℕ} {L : ℝ}

open LeanLibrary.ExteriorCylinder LeanLibrary.ExteriorTower LeanLibrary.LocalExteriorLift
open LeanLibrary.FamilyReturn LeanLibrary.SignedFamily LeanLibrary.DigitReturn
open LeanLibrary.RotationInverse LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.PetalExtension
open LeanLibrary.RotationOutlet LeanLibrary.LocatedReturn LeanLibrary.SignedOrbit
open LeanLibrary.SatelliteTower
variable {t z : ℂ} {m₀ : ℤ}

open LeanLibrary.CriticalInverse LeanLibrary.InouShishikura
variable {o : Selection} {u₀ : Stage o d} {f₀ : ℕ → Stage o d}

open LeanLibrary.OutgoingPassage LeanLibrary.OutgoingRigidity LeanLibrary.QuantitativeInverse
variable {b₀ Z₀ Y₀ : ℂ → ℂ} {H₀ C₀ K₀ : ℝ} {j₀ : ℕ} {a₀ : ℕ → ℂ}

variable {e : Calibration} {k₀ : ℕ}

open LeanLibrary.AnalyticMotion
variable {P₀ U₀ : ℕ → ℂ → ℂ} {M₀ : ℕ → ℝ} {S₀ : ℕ → Set ℂ}


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {s : ℂ} {p₀ : Stage o (d+1)} {f₁ : ℕ → Stage o (d+1)}
open LeanLibrary.SectorReflection
open scoped ComplexConjugate

variable {f₂ : ℕ → Stage e.selection d} {g₂ : ℂ → ℂ} {S₂ : Set ℂ}


open LeanLibrary.SignedFatouSheet

def Stage.locate (f : Stage o d) (p : ℂ × ℂ) :=
  invFunOn (f.inverseFatou p.1) (SignedFatouSheet.strip f.angle (ball 0 f.width) o.loss p.1)
    (scaled (f.angle p.1) p.2) - 1

theorem Stage.Early.unscale (_h : u₀.Early t w) :
    scaled (u₀.angle t) (u₀.attracting (t,w)) = u₀.inverseFatou t (w+1) := by
  simp only [scaled,attracting,mul_div_cancel₀ _ cv_nonzero,mul_div_cancel_left₀ _
    (show turn (u₀.angle t) ≠ 0 from Complex.exp_ne_zero _)]

theorem Stage.Early.locate (h : u₀.Early t w) :
    u₀.locate (t,u₀.attracting (t,w)) = w := by
  have hs := signed_sheet o.valid.pick h.1.inputs
    (show SheetVertex.Sign (-1) from Or.inr rfl)
  change invFunOn (u₀.inverseFatou t) _ (scaled (u₀.angle t) (u₀.attracting (t,w)))-1 = w
  rw [h.unscale,sub_eq_iff_eq_add]
  exact (hs.injective t).leftInvOn_invFunOn (show w+1 ∈
    SignedFatouSheet.strip u₀.angle (ball 0 u₀.width) o.loss t from h.2)

theorem Stage.Early.injective (h : u₀.Early t w) (hv : u₀.Early t v)
    (he : u₀.attracting (t,w) = u₀.attracting (t,v)) : w = v := by
  exact h.locate.symm.trans ((congrArg (fun z => u₀.locate (t,z)) he).trans hv.locate)

theorem Stage.Early.inverse (h : u₀.Early t w) :
    AnalyticAt ℂ u₀.locate (t,u₀.attracting (t,w)) := by
  have hs := signed_sheet o.valid.pick h.1.inputs
    (show SheetVertex.Sign (-1) from Or.inr rfl)
  have he := HolomorphicCollar.inverse_analytic hs (p := t)
    (y := scaled (u₀.angle t) (u₀.attracting (t,w))) ⟨w+1,h.2,h.unscale.symm⟩
  let L (p : ℂ × ℂ) := (p.1,scaled (u₀.angle p.1) p.2)
  have ha : AnalyticAt ℂ L (t,u₀.attracting (t,w)) :=
    analyticAt_fst.prod ((analyticAt_const.fun_mul analyticAt_snd).div
      ((turn_jet.1 _ (mem_univ _)).comp (f := u₀.angle ∘ Prod.fst)
        ((h.1.angle t h.2.1).comp (f := Prod.fst) analyticAt_fst)) (Complex.exp_ne_zero _))
  exact (he.comp (f := L) ha).fun_sub analyticAt_const

end LeanLibrary.EscapePaths
