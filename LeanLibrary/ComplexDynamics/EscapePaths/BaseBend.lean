module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseMotionPath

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


theorem NearPath.by_sign (h : NearPath a f C) (hs : s = 1 ∨ s = -1) :
    NearPath a (fun t => s*f t) (fun n t z => s*C n t z) := by
  obtain ⟨ρ,hρ,hh⟩ := h.joint
  refine ⟨continuous_const.mul h.cont,
    h.hol.mono fun _ hp t => analyticAt_const.fun_mul (hp t),⟨ρ,hρ,?_⟩,?_⟩
  · filter_upwards [hh] with n hn using continuousOn_const.mul hn
  intro ε he
  filter_upwards [h.limit _ he] with p hp t
  rw [← mul_sub,norm_mul,show ‖s‖ = 1 by rcases hs with rfl|rfl <;> simp,one_mul]
  exact hp _

theorem FirstOutlet.bend (h : FirstOutlet f₅ Y)
    (hf : Continuous f) (hr : ∀ t, f t ∈ outlet (-e.loss) ∧ runsAway Q₀ (Y (f t)))
    (ht : ∀ a, Tendsto (uncurry B) (nearby a) (𝓝 0))
    (ha : ∀ a, ∀ᶠ p in nearby a, AnalyticAt ℂ (B p.1) p.2) :
    TargetMotion (fun n => (f₅ n).escapingSet)
      (fun t => target ((f₅ 0).direction*f t))
      (fun n t z => target ((f₅ 0).direction*EscapePaths.bend f B n t z)) := by
  have hh (a) := near_bend hf (ht a) (ha a)
  refine motion_of_near (fun a => ((hh a).by_sign h.sign).project) ?_
  intro a
  apply (hh a).transfer (P := fun p =>
    target ((f₅ 0).direction*p.2.2) ∈ (f₅ p.1).escapingSet p.2.1)
  intro t
  simpa only [Origin.offset,add_zero] using h.read_runs (hr t).1 (hr t).2 a

def FirstPortSet (Y U : ℂ → ℂ) (L : ℝ) (s : ℂ) :=
  component (filledDomain Q₀ D₀ Y (outValue U) L s 0)

def FirstJoin (f : ℕ → Origin e.selection) (D : Set ℂ) (p : ℂ) (B : ℕ → ℂ → ℂ) :=
  ∃ q W, TargetMotion (fun n => (f n).escapingSet) q W ∧ (∀ t, q t ∉ D) ∧ q 1 = p ∧
    (∀ n z, W n 0 z = target ((f 0).direction*B n z)) ∧ ∀ n z, W n 1 z = p

theorem FirstOutlet.join (h : FirstOutlet f₅ Y)
    (hc : PassageCharts Q₀ D₀ Y (outValue U) (-e.loss) A₀)
    (hu : MarkedStrip.Parametrization Qzero U)
    (hw : w ∈ outlet (-e.loss)) (hz : runsAway Q₀ (Y w))
    (hv : v ∈ outlet (-e.loss)) (hr : runsAway Q₀ (Y v))
    (ht : ∀ a, Tendsto (uncurry B) (nearby a) (𝓝 v))
    (ha : ∀ a, ∀ᶠ p in nearby a, AnalyticAt ℂ (B p.1) p.2) :
    FirstJoin f₅ (FirstPortSet Y U (-e.loss) (f₅ 0).direction)
      (target ((f₅ 0).direction*w)) B := by
  obtain ⟨m,f,hf,he,h₀,h₁⟩ := hc.base_bridge hv hw hr hz
  let A := fun n z => B n z - v
  have hh := h.bend (B := A) hf he (fun a => by
    have hx := (ht a).sub_const v
    rw [sub_self] at hx
    exact hx)
    (fun a => (ha a).mono fun _ hp => hp.fun_sub analyticAt_const)
  refine ⟨_,_,hh,?_,?_,?_,?_⟩
  · intro t hx
    apply hc.toAbelPair.reject_large (c := 0) hu h.sign (he t).1 (he t).2
    rw [add_zero]; exact connectedComponentIn_subset _ _ hx
  · rw [h₁]; simpa using signed_minus (c := 0) h.sign w m
  · intro n z
    simp only [EscapePaths.bend,h₀,A,timePoint,show (0:J).val = (0:ℝ) from rfl,ofReal_zero,
      sub_zero,one_mul,show v-m+(B n z-v) = B n z-m by ring]
    simpa using signed_minus (c := 0) h.sign (B n z) m
  · intro n z
    simp only [EscapePaths.bend,h₁,timePoint,show (1:J).val = (1:ℝ) from rfl,ofReal_one,
      sub_self,zero_mul,add_zero]
    simpa using signed_minus (c := 0) h.sign w m

end LeanLibrary.EscapePaths
