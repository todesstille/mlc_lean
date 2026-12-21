module

public import LeanLibrary.ComplexDynamics.EscapePaths.TraceOverlap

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

open LeanLibrary.PhysicalFlight LeanLibrary.FixedPointSplitting
variable {F₀ U₁ X₁ Λ₁ Z₁ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {R₁ : ℂ → ℝ}
variable {P₂ P₃ : ℂ × ℂ → ℂ}

variable {P₁ : ℕ → ℂ × ℂ → Prop}


/-- The two logarithms of the same normalized chart are written in
the shifted coordinates of the passage. The second runs over the
vertical cone. Both tests refer to the actual escape sets. -/
structure WindowLogs (U : ℂ → ℂ) (P₂ P₃ : ℂ × ℂ → ℂ) (t a s : ℂ)
    (D S : Set ℂ) (R H₀ ρ L : ℝ) : Prop where
  positive : 0 < ρ
  sign : s = 1 ∨ s = -1
  panel : ∀ z ∈ insideBand R 0, AnalyticAt ℂ P₂ (t,z)
  extension : ∀ z : ℂ, z+1 ∈ cone H₀ → AnalyticAt ℂ P₃ (t,z)
  target_eq : ∀ z ∈ insideBand R 0, turn a * target (P₂ (t,z)) = U z
  panel_read : ∀ z ∈ insideBand R 0, turn t * target (s*z) ∈ S →
    turn a * target (P₂ (t,z)) ∈ D
  cone_read : ∀ z : ℂ, z+1 ∈ cone H₀ → turn t * target (s*z) ∈ S →
    turn a * target (P₃ (t,z)) ∈ D
  agree : ∀ z ∈ insideBand R 0, z+1 ∈ cone H₀ → P₂ (t,z) = P₃ (t,z)
  tilt : ∀ z ∈ insideBand R 0, |(P₂ (t,z)).re| ≤ L + 4*ρ*|(P₂ (t,z)).im|
  side_tilt : ∀ κ, ρ ≤ κ → κ ≤ 1/8 → ∀ z : ℂ, z+1 ∈ steep κ H₀ →
    |(P₃ (t,z)).re| ≤ L + 16*κ*|(P₃ (t,z)).im|
  relative : ∀ κ, ρ ≤ κ → κ ≤ 1/8 → ∀ z w : ℂ,
    z+1 ∈ steep κ H₀ → w+1 ∈ steep κ H₀ → w.im = z.im →
    (P₃ (t,z)).im < 0 ∧ |(P₃ (t,w)).im| ≤ 4*|(P₃ (t,z)).im|

def tickNext (p : ℂ × ℂ) := (p.1,p.2+1)

def logClock (U₁ Λ₁ Z₁ : ℂ → ℂ → ℂ) (A : ℂ → ℂ) :=
  resetLog U₁ Λ₁ Z₁ A ∘ tickNext

theorem tickNext_analytic (ξ : ℂ × ℂ) : AnalyticAt ℂ tickNext ξ :=
  analyticAt_fst.prod (analyticAt_snd.fun_add analyticAt_const)

theorem panel_next (hz : z ∈ insideBand (R-1) 0) : z+1 ∈ openPanel R := by
  obtain ⟨hl,hu⟩ := hz
  rw [sub_zero] at hu
  simp only [openPanel,mem_ofPred_eq,add_re,one_re]
  constructor <;> linarith

theorem LogPanels.fit (h : LogPanels U₁ X₁ Λ₁ Z₁ R₁ K H₀)
    (ht : t ∈ K) (hc : SignedCone F a (U₁ t) (X₁ t) (R₁ t) H₀)
    (hd : SlantedLogs (U₁ t) (X₁ t) (Λ₁ t) (Z₁ t) (R₁ t) H₀ ρ L)
    (hρ : ρ ≤ 1/32) (hs : s = 1 ∨ s = -1)
    (ha : AnalyticAt ℂ A (U₁ t 2/criticalValue))
    (he : target (A (U₁ t 2/criticalValue)) = U₁ t 2/criticalValue)
    (hm : ‖A (U₁ t 2/criticalValue)‖ ≤ r)
    (hp : ∀ z ∈ insideBand (R₁ t-1) 0, turn t * target (s*z) ∈ S →
      turn a*U₁ t (z+1)/criticalValue ∈ D)
    (hq : ∀ z ∈ cone H₀, turn t * target (s*z) ∈ S →
      turn a*X₁ t z/criticalValue ∈ D) :
    WindowLogs (fun z => turn a*U₁ t (z+1)/criticalValue) (logClock U₁ Λ₁ Λ₁ A)
      (logClock U₁ Λ₁ Z₁ A) t a s D S (R₁ t-1) H₀ ρ (tiltCost L r) := by
  obtain ⟨j,hj,hb⟩ := hd.reset_bound hc.width hρ he hm
  have heq : logMove U₁ Λ₁ A t = j := hj
  have eq (z : ℂ) (hz : z ∈ insideBand (R₁ t-1) 0) :
      turn a * target (logClock U₁ Λ₁ Λ₁ A (t,z)) = turn a*U₁ t (z+1)/criticalValue := by
    simp only [logClock,comp_apply,resetLog,tickNext,heq,target_shift,
      band_target hd.marked (openPanel_in (panel_next hz) le_rfl),mul_div_assoc]
  refine ⟨hd.positive,hs,fun z hz => (h.reset_panel ht ha (panel_next hz)).comp
      (f := tickNext) (tickNext_analytic _),
    fun z hz => (h.reset_cone ht ha hz).comp (f := tickNext) (tickNext_analytic _),eq,
    fun z hz hx => (eq z hz).symm ▸ hp z hz hx,?_,?_,?_,?_,?_⟩
  · intro z hz hx
    have hh := hq (z+1) hz (by simpa using
      (show turn t * target (s*(z+↑(1:ℕ))) ∈ S by rw [signed_shift hs]; exact hx))
    simp only [logClock,comp_apply,resetLog,tickNext,heq,target_shift,
      hd.lifted.projects _ hz,← mul_div_assoc]
    exact hh
  · intro z hz hu
    simp only [logClock,comp_apply,resetLog,tickNext,
      hd.band_eq hc hu (openPanel_in (panel_next hz) le_rfl)]
  · intro z hz
    simp only [logClock,comp_apply,resetLog,tickNext,heq]
    exact transfer_tilt (hd.slope _ (openPanel_in (panel_next hz) le_rfl)) hb
  · intro κ hκ hk z hz
    simp only [logClock,comp_apply,resetLog,tickNext,heq]
    exact transfer_tilt (hd.tilt hc hκ hk hz).2 hb
  intro κ hκ hk z w hz hw h'
  simp only [logClock,comp_apply,resetLog,tickNext,heq,add_im,intCast_im,add_zero]
  exact ⟨hd.negative hc (steep_subset (by linarith : κ ≤ 1) hz),
    hd.compare hc hκ hk hz hw (by simp [h'])⟩

end LeanLibrary.EscapePaths
