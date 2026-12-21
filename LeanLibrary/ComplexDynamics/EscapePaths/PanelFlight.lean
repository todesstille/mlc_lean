module

public import LeanLibrary.ComplexDynamics.EscapePaths.ActualReading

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

open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.EndMultiplier
open LeanLibrary.MarkedAtlas LeanLibrary.PhysicalFlight LeanLibrary.HighTransit
open LeanLibrary.CylinderEnd LeanLibrary.LiftSeam LeanLibrary.PerturbedAtlas
open LeanLibrary.SectorAtlas
open LeanLibrary.CubicLog LeanLibrary.ModelCollar LeanLibrary.DeckTransit
variable {H₁ D₁ r₁ : ℝ} {T₁ φ₁ : ℂ → ℂ}


/-- Use the calibrated high sample to get the *small* parent orbit,
not just a return somewhere in the parent domain. -/
theorem panel_flight
    (fr : MarkedAtlas.Frame F S a U R r n H₁ D₁ T₁ N t)
    (sa : MarkedAtlas.Samples F a s n H₁ D₁ T₁ N t φ₁)
    (hs : SheetVertex.Sign s) (hl : n ≤ l) (ht : 10000*(r+l) ≤ a⁻¹.re)
    (hw : w ∈ CubicLog.strip) (hh : H₁+1 < s.re*w.im)
    (hc : panel s .a w ∈ collar) :
    ∃ z, a⁻¹.re-10006*l ≤ z.re ∧ z.re+2 ≤ R ∧
      Trip F a l (U z) (U w) ∧
      turn (LocatedReturn.angle F a s) * φ₁ (panel s .a w) = criticalValue * cylinder s z := by
  obtain ⟨R',ρ,ε,K,Z,m,p,hn,hv,d,u,win,b,hD,hk,hB,_,_,_,rfl⟩ := fr
  have ee : Room a t R r := ⟨u.large,by linarith [u.interior,Nat.cast_nonneg (α := ℝ) m]⟩
  have hr : r ≤ n := by linarith [b.left,b.depth,win.budget,tolerance_pos]
  have hi : threshold D₁ n K ≤ |w.im| := by
    rw [← CylinderEnd.height hs]
    linarith [le_abs_self (s.re*w.im)]
  have he := (PhysicalFlight.sufficient b hw hD hk hi).2
  obtain ⟨heq,_⟩ := entry_pad p hn win he hl ht
  have hq := both_ends p hn hv win d ee b hD hk hB hl ht
  obtain ⟨hu,hu'⟩ := hq.position _ hw hi
  refine ⟨_,?_,hu',hq.orbit _ hw hi,?_⟩
  · linarith [(show (n:ℝ) ≤ l by exact_mod_cast hl)]
  obtain ⟨z,hz,hz'⟩ := sa w hw hh hc
  have hm := (entry_pad p hn win he le_rfl (by
    linarith [(show (n:ℝ) ≤ l by exact_mod_cast hl)])).2
  rw [Bridge.unique p hn hz hm] at hz'
  rw [hz',heq]
  exact congrArg (criticalValue * ·) ((cylinder_eq hs).mpr (Or.inr ⟨l-n,rfl⟩))

end LeanLibrary.EscapePaths
