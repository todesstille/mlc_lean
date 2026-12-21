module

public import LeanLibrary.ComplexDynamics.EscapePaths.Rephased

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

variable {Λₙ : ℕ → ℂ × ℂ → ℂ} {Xₙ : ℕ → ℂ → ℂ → ℂ}

variable {M₂ : ℝ} {S₁ : Set ℂ}

local notation "east" => Filter.comap Complex.re atTop

variable {B₂ : ℕ → ℂ → ℂ}

variable {B₃ : ℕ → ℂ → ℂ}


def projectedClock (s : ℂ) (B₁ B₂ : ℕ → ℂ → ℂ) :=
  fun n z => target (s * B₂ n z + B₁ n z)

def MovingLink (D : Set ℂ) (E : ℕ → ℂ → Set ℂ) (u : ℂ) (B₂ B₃ : ℕ → ℂ → ℂ) :=
  ∃ q W, TargetMotion E q W ∧ (∀ t, q t ∉ D) ∧ q 1 = u ∧
    ∀ a, ∀ᶠ p in nearby a, W p.1 0 p.2 = B₂ p.1 p.2 ∧ W p.1 1 p.2 = B₃ p.1 p.2

theorem LinkMotion.project (h : LinkMotion F D G E W Y L v u k l f H)
    (hd : LinkData F D G E b W q σ)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c)
    (hj : Rejects F D Y (outlet L) K s c)
    (hv : v ∈ outlet L) (hu : u ∈ outlet L)
    (hx : History F D (Y v) (target (b 0)) k)
    (hy : History F D (Y u) (target (b 0)) l)
    (hp : PreimageClock G Tₙ B W v k B₂) (hr : PreimageClock G Tₙ B W u l B₃) :
    MovingLink K E₁ (target (s*u+c)) (projectedClock s B₁ B₂) (projectedClock s B₁ B₃) := by
  obtain ⟨C,hC⟩ := common_lift ho.chart ho.op ho.analytic h.cont h.inside
    (fun t => (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (ho.analytic _ (h.inside t))).mp
      ⟨_,ho.op.mem_nhds (h.inside t),ho.inj⟩)
    (W := resample B H) (fun a => h.path.substitute (ho.parent a) (ho.hol a))
  have ht (a : ℂ) : Tendsto (fun p : ℕ × ℂ => (p.1,B p.1 p.2)) (nearby a) (nearby 0) :=
    tendsto_fst.prodMk (ho.parent a)
  have he (a : ℂ) := (((hC a).path.by_sign ho.sign).offset (ho.offset a) (ho.shift a)).project
  refine ⟨_,_,motion_of_near he ?_,fun t => hj _ (h.inside t) (h.transient_at t),
    by simp only [comp_apply,h.stop],?_⟩
  · intro a
    filter_upwards [(hC a).path.transfer (fun t => ho.read a _ (h.inside t)),
      (ht a).eventually h.outer,(hC a).value] with p hh h₁ hv' t
    apply hh t
    rw [hv' t]
    exact h₁ t
  intro a
  filter_upwards [hp.identify ho hd hx h.left hC hv h.start rfl a,
    hr.identify ho hd hy h.right hC hu h.stop rfl a] with p h₀ h₁
  simp only [projectMotion,projectedClock,comp_apply,h₀,h₁,and_self]

theorem PassageCharts.moving_link (h : PassageCharts F D Y U L A₀)
    (hd : LinkData F D G E b W q σ)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c)
    (hj : Rejects F D Y (outlet L) K s c)
    (hv : v ∈ outlet L) (hu : u ∈ outlet L)
    (hx : History F D (Y v) (target (b 0)) k)
    (hy : History F D (Y u) (target (b 0)) l)
    (hp : PreimageClock G Tₙ B W v k B₂) (hr : PreimageClock G Tₙ B W u l B₃) :
    MovingLink K E₁ (target (s*u+c)) (projectedClock s B₁ B₂) (projectedClock s B₁ B₃) := by
  obtain ⟨n,f,H,hH⟩ := h.link hd hv hu hx hy
  have hh := hH.project hd ho hj (outlet_sub hv _) (outlet_sub hu _)
    (h.earlier hv hx _) (h.earlier hu hy _) (hp.retreat ho hv n) (hr.retreat ho hu n)
  have he (P : ℕ → ℂ → ℂ) : projectedClock s B₁ (leftBy P n) = projectedClock s B₁ P :=
    funext fun _ => funext fun _ => signed_minus ho.sign _ _ _
  rwa [signed_minus ho.sign,he,he] at hh

end LeanLibrary.EscapePaths
