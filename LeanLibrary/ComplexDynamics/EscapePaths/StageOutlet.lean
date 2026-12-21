module

public import LeanLibrary.ComplexDynamics.EscapePaths.BandAbel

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

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)

variable {s : ℂ}

open LeanLibrary.OutgoingRigidity LeanLibrary.SignedFatouSheet


def Stage.endTime (f : Stage o d) (t w : ℂ) := w + 1 + f.flight t

def Stage.repelling (f : Stage o d) (p : ℂ × ℂ) :=
  turn (f.angle p.1) * f.inverseFatou p.1 (f.endTime p.1 p.2) / criticalValue

def Stage.parentMap (f : Stage o d) (p : ℂ × ℂ) :=
  turn p.1 * (f.family p.1 (criticalValue * p.2) / criticalValue)

def Stage.parentExternal (f : Stage o d) (a : ℂ) := scaled a ⁻¹' f.external a

def Stage.Placed (f : Stage o d) (t w : ℂ) :=
  f.Room ∧ t ∈ ball (0:ℂ) f.width ∧ 1 < (f.endTime t w).re ∧
    (f.endTime t w).re < |(f.angle t)⁻¹.re|-o.loss+1

theorem Stage.Placed.band (h : u₀.Placed t w) : u₀.endTime t w ∈ u₀.band t :=
  ⟨h.2.2.1.le,h.2.2.2.le⟩

theorem Stage.Placed.analytic (h : u₀.Placed t w) :
    AnalyticAt ℂ u₀.repelling (t,w) := by
  have hs := signed_sheet o.valid.pick h.1.inputs
    (show SheetVertex.Sign (-1) from Or.inr rfl)
  have he := HolomorphicCollar.sheet_analytic hs (p := t) (x := u₀.endTime t w)
    ⟨h.2.1,h.2.2⟩
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ => u₀.angle p.1) (t,w) :=
    (h.1.angle t h.2.1).comp (f := (Prod.fst : ℂ × ℂ → ℂ)) (x := (t,w)) analyticAt_fst
  have hf : AnalyticAt ℂ (fun p : ℂ × ℂ => u₀.flight p.1) (t,w) :=
    (h.1.flight t h.2.1).comp (f := (Prod.fst : ℂ × ℂ → ℂ)) (x := (t,w)) analyticAt_fst
  have ht : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1,u₀.endTime p.1 p.2)) (t,w) :=
    analyticAt_fst.prod ((analyticAt_snd.fun_add analyticAt_const).fun_add hf)
  exact (((turn_jet.1 _ (mem_univ _)).comp ha).fun_mul (he.comp
    (f := fun p : ℂ × ℂ => (p.1,u₀.endTime p.1 p.2)) ht)).div_const

theorem Stage.Placed.abel (h : u₀.Placed t w) (h' : u₀.Placed t (w+1)) :
    u₀.repelling (t,w+1) = u₀.parentMap (u₀.angle t,u₀.repelling (t,w)) := by
  have he : u₀.endTime t (w+1) = u₀.endTime t w + 1 := by unfold endTime; ring
  have hv := h'.band
  rw [he] at hv
  have hh := (h.1.valid h.2.1).abel h.band hv
  simp only [repelling,parentMap,he,← hh,twist,← mul_div_assoc,mul_div_cancel₀ _ cv_nonzero]

end LeanLibrary.EscapePaths
