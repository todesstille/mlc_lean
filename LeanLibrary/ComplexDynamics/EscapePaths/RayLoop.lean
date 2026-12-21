module

public import LeanLibrary.ComplexDynamics.EscapePaths.RaySegment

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


theorem base_external_open (hz : z ∈ baseExterior 0 0) :
    ∀ᶠ p in 𝓝 ((0:ℂ),z), p.2 ∈ baseExterior 0 p.1 := by
  have ha : ContinuousAt (fun p : ℂ × ℂ => (p.1,scaled p.1 p.2)) ((0:ℂ),z) :=
    continuousAt_fst.prodMk ((continuousAt_const.mul continuousAt_snd).div
      ((turn_deriv 0).continuousAt.comp (f := Prod.fst) (x := ((0:ℂ),z)) continuousAt_fst) (Complex.exp_ne_zero _))
  exact (ha.eventually ((start_open 1).eventually_mem
    (show ((0:ℂ),scaled 0 z) ∈ Total (ball 0 1) ExteriorCylinder.start
      from ⟨mem_ball_self one_pos,hz⟩))).mono fun _ h => h.2

def still (q : J → ℂ) (_n : ℕ) (t : J) (_z : ℂ) := q t

theorem near_still (hq : Continuous q) (a : ℂ) : NearPath a q (still q) := by
  refine ⟨hq,Eventually.of_forall fun _ _ => analyticAt_const,
    ⟨1,one_pos,Eventually.of_forall fun _ => (hq.comp continuous_fst).continuousOn⟩,?_⟩
  intro ε hε
  exact Eventually.of_forall fun _ _ => by simpa [still] using hε.le

theorem FirstOutlet.read_ray (h : FirstOutlet f₅ Y)
    (hw : w ∈ outlet (-e.loss)) (hz : Y w ∈ baseRay) (a : ℂ) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w),
      target ((f₅ 0).direction * p.2.2 + (f₅ p.1).offset p.2.1) ∈
        (f₅ p.1).escapingSet p.2.1 := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1)) (atTop ×ˢ 𝓝 (a,w)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have he := ((h.parent a).comp ht).prodMk_nhds ((h.chart a).limit w hw)
  filter_upwards [he.eventually (base_external_open (base_ray_external hz)),h.read a w hw]
    with p hp hh using hh hp

/-- At the very first step the logarithmic loop can be kept fixed
throughout the perturbation. The sign only changes its orientation. -/
theorem FirstOutlet.loop (h : FirstOutlet f₅ Y)
    (hx : PassageCharts Q₀ D₀ Y (outValue U) (-e.loss) (normalizedCoeff Qzero))
    (hu : MarkedStrip.Parametrization Qzero U) :
    ∃ b, BoundaryLoop (filledDomain Q₀ D₀ Y (outValue U) (-e.loss) (f₅ 0).direction 0) b ∧
      LogMotion (fun n => (f₅ n).escapingSet) b (still b) ∧
      ∀ t, ∃ w ∈ outlet (-e.loss), Y w ∈ baseRay ∧ b t = (f₅ 0).direction*w := by
  obtain ⟨q,hq,hV,h₁,hR⟩ := base_segment hx
  obtain ⟨b,W,hb,hm,hw⟩ := signed_motion (E := fun n => (f₅ n).escapingSet) h.sign (near_still hq) h₁
    (fun _ => Eventually.of_forall fun _ => h₁) h.offset h.shift
    (fun t => hx.toAbelPair.reject_large hu h.sign (hV t) (base_ray_large (hR t)))
    (fun a => (near_still hq a).transfer (P := fun p =>
      target ((f₅ 0).direction*p.2.2+(f₅ p.1).offset p.2.1) ∈ (f₅ p.1).escapingSet p.2.1)
      (fun t => h.read_ray (hV t) (hR t) a))
  have he : W = still b := by
    funext n t z
    obtain ⟨u,h₀,hw'⟩ := hw t
    rw [hw',still,still,h₀]; rfl
  refine ⟨b,hb,he ▸ hm,?_⟩
  intro t
  obtain ⟨u,h₀,_⟩ := hw t
  exact ⟨q u,hV u,hR u,by simpa using h₀⟩

end LeanLibrary.EscapePaths
