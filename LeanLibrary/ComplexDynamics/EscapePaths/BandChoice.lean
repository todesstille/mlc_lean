module

public import LeanLibrary.ComplexDynamics.EscapePaths.BandPowers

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

variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}


def Stage.reached (f : Stage o d) (F : ℂ → ℂ) (t v p : ℂ) :=
  ∃ w z k, CylinderRead F (fun w => f.repelling (t,w)) (fun z => f.attracting (t,z))
    {w | f.Placed t w} {z | f.Early t z} f.direction (f.offset t) f.reserve v p w z k

open scoped Classical

def Stage.value (f : Stage o d) (F : ℂ → ℂ) (t v : ℂ) :=
  if h : ∃ p, f.reached F t v p then h.choose else 0

theorem Stage.reached.value (h : u₀.reached F t v p) :
    u₀.value F t v = p := by
  have he : ∃ y, u₀.reached F t v y := ⟨p,h⟩
  rw [Stage.value,dite_eq_left he]
  obtain ⟨_,_,_,ha⟩ := he.choose_spec
  obtain ⟨_,_,_,hb⟩ := h
  exact ha.unique hb u₀.sign_direction (fun _ hx _ hy he => Stage.Early.injective hx hy he)

theorem Stage.early_value (hf : u₀.Fits t F) (hw : u₀.Placed t w) (hz : u₀.Early t z)
    (hb : |w.re| < u₀.reserve) (hm : z.re < u₀.reserve) (hk : (k:ℝ) < u₀.reserve)
    (hi : target (u₀.direction*w+u₀.offset t) = v)
    (he : F^[k] (u₀.repelling (t,w)) = u₀.attracting (t,z)) :
    u₀.value F t v = target (u₀.direction*z) :=
  Stage.reached.value ⟨w,z,k,hw,hb,hk,hi,he,rfl,fun _ hh => hw.steps hf hh,
    fun _ hh => ⟨hz.later hm hh,hz.steps hf (hz.later hm hh)⟩⟩

/-- Single valued map for all finite readings. Its definition at
unreached points is temporary, prior to filling in the central disk. -/
def Stage.fullMap (f : Stage o d) (G : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :=
  turn p.1 * f.value (fun z => G (f.angle p.1,z)) p.1 p.2

end LeanLibrary.EscapePaths
