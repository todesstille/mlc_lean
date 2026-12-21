module

public import LeanLibrary.ComplexDynamics.EscapePaths.FlowProjection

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


/-- A finite reading on the limit and its continuation use precisely the
same number of parent iterates. The two moving logarithms have specified
limits, including their integer parts. -/
structure Continuation (f : ℕ → Stage o d) (G : ℕ → ℂ × ℂ → ℂ)
    (a v w z : ℂ) (k : ℕ) (Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ) : Prop where
  start : Flow (a,v) Wₙ w
  finish : Flow (a,v) Zₙ z
  exact_step : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v),
    let f' := f p.1
    let t := p.2.1
    let w' := Wₙ p.1 p.2
    let z' := Zₙ p.1 p.2
    f'.Placed t w' ∧ f'.Early t z' ∧
    target (f'.direction*w'+f'.offset t) = p.2.2 ∧
    (frozen G p.1 (f'.angle t))^[k] (f'.repelling (t,w')) = f'.attracting (t,z') ∧
    (p.2.2 ∈ f'.escapingSet t ↔ turn t * target (f'.direction*z') ∈ f'.escapingSet t)

theorem StageLimit.finite (h : StageLimit f₀ g S) (ho : OffsetLimit f₀ c)
    (ht : OutletLimit f₀ Y) (hi : InletLimit f₀ (outValue U))
    (hu : MarkedStrip.Parametrization g₂ U)
    (hs : F 0 = 0) (hg : RootFamily 0 F D G)
    (hr : Reads F D G (fun n => (f₀ n).parentExternal))
    (a : ℂ) (hw : w ∈ outlet (-o.loss)) (hz : z ∈ EscapePaths.inlet)
    (hv : v = target ((f₀ 0).direction*w+c))
    (hk : History F D (Y w) (outValue U z) k) :
    ∃ Wₙ Zₙ, Continuation f₀ G a v w z k Wₙ Zₙ := by
  obtain ⟨Wₙ,hw₀,hw₁⟩ := h.representative ho a hv
  have ht₀ := phase_flow a v
  have hw₂ := (ht₀.pair hw₀).eventually (Stage.placed h.large a hw)
  have he : Flow (a,w) (fun n => (f₀ n).repelling) (Y w) :=
    ⟨(Stage.placed h.large a hw).mono fun _ hp => hp.analytic,ht a w hw⟩
  have hα := Flow.cast (B := fun n => (f₀ n).angle)
    (Stage.angle_zero h.large a) ((Stage.angle_analytic h.large a).mono fun _ he => he.1) v
  obtain ⟨hy,hread⟩ := hk.flow hs hg hr (inlet_ne hu hz) hα (ht₀.apply hw₀ he)
  obtain ⟨hl,hm⟩ := hi.locate h.large hu a hz
  have hh : Flow (a,outValue U z) (fun n => (f₀ n).locate) z :=
    ⟨hm.mono fun _ hx => hx.1,hl⟩
  refine ⟨Wₙ,_,hw₀,ht₀.apply hy hh,?_⟩
  filter_upwards [hw₁,hw₂,hread,(ht₀.pair hy).eventually hm] with p hx hp heq hq
  refine ⟨hp,hq.2.1,hx,hq.2.2.symm,?_⟩
  exact (hx ▸ hp.read.symm).trans (heq.trans
    ((iff_of_eq (congrArg (fun z => z ∈ (f₀ p.1).parentExternal ((f₀ p.1).angle p.2.1))
      hq.2.2.symm)).trans hq.2.1.read))

end LeanLibrary.EscapePaths
