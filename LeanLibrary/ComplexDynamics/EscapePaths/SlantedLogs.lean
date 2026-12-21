module

public import LeanLibrary.ComplexDynamics.EscapePaths.ConeOverlap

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

variable {f₃ : ℕ → Stage e.selection (d+1)} {σ : J → J} {A₀ : ℂ}

open LeanLibrary.ProperInverseDisk
local notation "Q₀" => normalizeValue Qzero
local notation "D₀" => ({(4:ℂ)}ᶜ : Set ℂ)

open LeanLibrary.SignedFatouSheet
variable {u₁ : Origin o} {f₄ : ℕ → Origin o}
variable {u₂ : Origin e.selection} {f₅ : ℕ → Origin e.selection}
variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}

variable {E₁ : ℕ → ℂ → Set ℂ} {B₁ : ℕ → ℂ → ℂ} {Tₙ : ℕ → ℂ × ℂ → ℂ}
variable {Z : ℂ → ℂ} {η₀ : ℂ} {m₁ : ℤ}

variable {Rₙ : ℕ → ℂ → ℝ} {Uₙ Vₙ : ℕ → ℂ × ℂ → ℂ}
variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Dₙ : ℕ → ℕ} {l₀ : ℤ} {x₀ : ℝ} {M₁ : ℕ → ℤ}

open LeanLibrary.ConicalChart
variable {ρ κ₀ : ℝ} {Λ : ℂ → ℂ}

open LeanLibrary.OrbitComparison LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel LeanLibrary.ChildLift
open LeanLibrary.ReflectedChild
variable {X₀ : ℂ → ℂ}


structure SlantedLogs (U X Λ Z : ℂ → ℂ) (R H₀ ρ L : ℝ)
    : Prop extends PanelLogs U X Λ Z R H₀ where
  positive : 0 < ρ
  slope : ∀ z ∈ band R, |(Λ z).re| ≤ L + 4*ρ*|(Λ z).im|

theorem Slanted.prepare (h : Slanted e ρ L) (hb : Based F S)
    (ha : a ∈ ball (0:ℂ) e.scale) (hs : LiftSeam.sector a) (hi : SheetVertex.Sign s)
    (ht : |a⁻¹.im| ≤ ρ*|a⁻¹.re|) :
    let U := surface e.strip F S a s
    let R := |a⁻¹.re|-e.loss+1
    ∃ X Λ Z, SignedCone F a U X R e.rise ∧ SlantedLogs U X Λ Z R e.rise ρ L := by
  obtain ⟨X,hX⟩ := e.has_cone hb ha hs hi
  obtain ⟨Λ,Z,hz⟩ := hX.logarithms e.rise_nonneg
  exact ⟨_,_,_,hX,hz,h.pos,h.bound _ _ hb _ ha hs _ hi ht _ _ hz.marked⟩

theorem SlantedLogs.axis (h : SlantedLogs U X Λ Z R H₀ ρ L)
    (hX : SignedCone F a U X R H₀) (hρ : ρ ≤ κ₀)
    (hw : w ∈ cone H₀) (he : w.re = 2) : |(Z w).re| ≤ L + 4*κ₀*|(Z w).im| := by
  rw [h.aligned ⟨hw,he⟩]
  exact (h.slope w (in_panel_two hX.width he)).trans (by gcongr)

theorem SlantedLogs.tilt (h : SlantedLogs U X Λ Z R H₀ ρ L)
    (hX : SignedCone F a U X R H₀) (hρ : ρ ≤ κ₀) (hk : κ₀ ≤ 1/8)
    (hz : z ∈ steep κ₀ H₀) :
    |(Z (axisTwo z)).im| ≤ 2*|(Z z).im| ∧ |(Z z).re| ≤ L + 16*κ₀*|(Z z).im| :=
  cone_tilt h.lifted.regular (fun _ hw => h.negative hX hw)
    (fun _ hw he => h.axis hX hρ hw he) (h.positive.le.trans hρ) hk hz

theorem SlantedLogs.compare (h : SlantedLogs U X Λ Z R H₀ ρ L)
    (hX : SignedCone F a U X R H₀) (hρ : ρ ≤ κ₀) (hk : κ₀ ≤ 1/8)
    (hz : z ∈ steep κ₀ H₀) (hw : w ∈ steep κ₀ H₀) (he : w.im = z.im) :
    |(Z w).im| ≤ 4*|(Z z).im| := by
  have hc := cone_disk hw.1
  have hd := steep_disk (show κ₀ ≤ 1 by linarith) hw
  have hp := hc (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hd)))
  have ht := halfplane_change (h.lifted.regular.mono hc)
    (fun _ hx => h.negative hX (hc hx)) hd
    (by rw [axisTwo_dist]; exact hw.2.le : dist w (axisTwo w) ≤ κ₀*(|w.im|/128)) (by linarith)
  have hu := (tilt_step (h.positive.le.trans hρ) hk (h.axis hX hρ hp (axisTwo_re _)) ht).2.1
  rw [show axisTwo w = axisTwo z by simp [axisTwo,he]] at hu
  linarith [(h.tilt hX hρ hk hz).1]

end LeanLibrary.EscapePaths
