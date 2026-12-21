module

public import LeanLibrary.ComplexDynamics.EscapePaths.HeightBudget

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


/-- Pinning a logarithm at one phase fixes the same lift at every bounded phase.
The parameter at which the lift is pinned is independent of the observation point. -/
theorem ProjectedFlow.pin (hf : ∀ a, ProjectedFlow Wₙ V U a)
    (hw : w ∈ V) (hn : U w ≠ 0) (hv : target v = U w)
    (hp : Tendsto (fun n => Wₙ n (0,w)) atTop (𝓝 v)) (a : ℂ) :
    Tendsto (fun p : ℕ × ℂ => Wₙ p.1 (p.2,w)) (nearby a) (𝓝 v) := by
  let T : ℕ → ℂ × ℂ → ℂ := fun n p => Wₙ n (p.2,w)
  have he (z : ℂ) : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.2,w))
      (atTop ×ˢ 𝓝 ((0:ℂ),z)) (atTop ×ˢ 𝓝 (z,w)) :=
    tendsto_fst.prodMk ((continuousAt_snd.tendsto.comp tendsto_snd).prodMk_nhds
      tendsto_const_nhds)
  have ht : ProjectedFlow T univ (fun _ => U w) 0 := by
    refine ⟨fun z _ => ?_,fun z _ => ((hf z).projects w hw).comp (he z)⟩
    filter_upwards [(he z).eventually ((hf z).regular _ hw)] with p h
    exact h.comp (f := fun q : ℂ × ℂ => (q.2,w)) (analyticAt_snd.prod analyticAt_const)
  have hx : FixedLog (fun _ => U w) (fun _ => v) univ :=
    ⟨fun _ _ => analyticAt_const,fun _ _ => hv⟩
  have hh := ht.follow isOpen_univ (convex_univ) (fun _ _ => analyticAt_const)
    (fun _ _ => hn) hx (mem_univ (0:ℂ)) (hp.comp tendsto_fst) (mem_univ a)
  exact hh.lim.comp (show Tendsto (fun p : ℕ × ℂ => (p.1,(0:ℂ),p.2))
    (nearby a) (atTop ×ˢ 𝓝 ((0:ℂ),a)) from
    tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd))

theorem ProjectedFlow.along (h : ProjectedFlow Wₙ V U a)
    (hφ : Tendsto φ atTop atTop) : ProjectedFlow (Wₙ ∘ φ) V U a := by
  have ht (z : ℂ) : Tendsto (fun p : ℕ × ℂ × ℂ => (φ p.1,p.2))
      (atTop ×ˢ 𝓝 (a,z)) (atTop ×ˢ 𝓝 (a,z)) :=
    (hφ.comp tendsto_fst).prodMk tendsto_snd
  exact ⟨fun z hz => (ht z).eventually (h.regular _ hz),
    fun z hz => (h.projects _ hz).comp (ht z)⟩

end LeanLibrary.EscapePaths
