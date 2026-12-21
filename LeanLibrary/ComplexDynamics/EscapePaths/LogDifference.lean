module

public import LeanLibrary.ComplexDynamics.EscapePaths.LogWindow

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


def liftDiff (Λ₁ : ℂ → ℂ → ℂ) (w : ℂ) (p : ℂ × ℂ) := Λ₁ p.1 p.2 - Λ₁ p.1 w

theorem liftDiff_cont (hV : Convex ℝ V) (ho : IsOpen V) (hw : w ∈ V) (hz : z ∈ V)
    (ht : ∀ᶠ t in 𝓝 a, ContinuousOn (Λ₁ t) V)
    (hc : ∀ x ∈ V, ContinuousAt (fun p : ℂ × ℂ => target (Λ₁ p.1 p.2)) (a,x)) :
    ContinuousAt (liftDiff Λ₁ w) (a,z) := by
  have ha := ht.self_of_nhds
  have hs : ContinuousAt (Λ₁ a) z := ha.continuousAt (ho.mem_nhds hz)
  have he : ContinuousAt (fun p : ℂ × ℂ => Λ₁ a p.2-Λ₁ a w) (a,z) :=
    (hs.comp (f := Prod.snd) continuousAt_snd).sub continuousAt_const
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := log_variation (half_pos hε)
  filter_upwards [continuousAt_fst.eventually ht,continuousAt_snd.eventually (ho.eventually_mem hz),
    log_window hV hw hz hc hδ,he.eventually (ball_mem_nhds _ (half_pos hε))]
    with p hp hv hl hb
  have hh := hV.segment_subset hw hv
  have hx := hd (convex_segment (𝕜 := ℝ) w p.2).isPreconnected (hp.mono hh) (ha.mono hh) hl
    w (left_mem_segment ..) p.2 (right_mem_segment ..)
  rw [← dist_eq_norm] at hx
  exact lt_of_le_of_lt (dist_triangle _ (Λ₁ a p.2-Λ₁ a w) _)
    ((add_lt_add hx (mem_ball.mp hb)).trans_eq (add_halves ε))

theorem target_recovers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hc : ContinuousAt f x) (hh : AnalyticAt ℂ (target ∘ f) x) :
    AnalyticAt ℂ f x := by
  have ha := target_analytic (f x)
  have hd := target_derivative (f x)
  apply ((ha.analyticAt_localInverse hd).comp (f := target ∘ f) hh).congr
  exact hc.eventually (ha.hasStrictDerivAt.eventually_left_inverse hd)

theorem liftDiff_analytic (hV : Convex ℝ V) (ho : IsOpen V) (hw : w ∈ V) (hz : z ∈ V)
    (ht : ∀ᶠ t in 𝓝 a, ContinuousOn (Λ₁ t) V)
    (hc : ∀ x ∈ V, AnalyticAt ℂ (fun p : ℂ × ℂ => target (Λ₁ p.1 p.2)) (a,x)) :
    AnalyticAt ℂ (liftDiff Λ₁ w) (a,z) := by
  apply target_recovers (liftDiff_cont hV ho hw hz ht (fun x hx => (hc x hx).continuousAt))
  have hg := (hc w hw).comp (f := fun p : ℂ × ℂ => (p.1,w)) (x := (a,z))
    (analyticAt_fst.prod analyticAt_const)
  apply ((hc z hz).div hg (Complex.exp_ne_zero _)).congr
  exact Eventually.of_forall fun p => (target_div _ _).symm

end LeanLibrary.EscapePaths
