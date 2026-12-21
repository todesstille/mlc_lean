module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopLimits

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


theorem LogMotion.clock_limit (h : LogMotion E b C) (a : ℂ) (x : ℝ) :
    Tendsto (fun p : ℕ × ℂ × ℝ => loopFamily C p.1 p.2.2 p.2.1)
      (atTop ×ˢ 𝓝 (a,x)) (𝓝 (loopClock b x)) := by
  have hp : Tendsto (fun p : ℕ × ℂ × ℝ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,x)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have hc := (loopClock_cont (h.near a).cont h.stop).continuousAt (x := x)
  have hh : Tendsto (fun p : ℕ × ℂ × ℝ => loopClock b p.2.2)
      (atTop ×ˢ 𝓝 (a,x)) (𝓝 (loopClock b x)) :=
    hc.tendsto.comp (continuousAt_snd.tendsto.comp tendsto_snd)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hp.eventually ((h.near a).limit _ (half_pos he)),
    Metric.tendsto_nhds.mp hh _ (half_pos he)] with p hu hv
  have hm : dist (loopFamily C p.1 p.2.2 p.2.1) (loopClock b p.2.2) ≤ ε/2 := by
    simpa only [loopFamily,loopClock_floor,dist_eq_norm,add_sub_add_right_eq_sub] using hu (tick p.2.2)
  exact (dist_triangle _ (loopClock b p.2.2) _).trans_lt (by linarith)

theorem LogMotion.entry_limit (h : LogMotion E b C) (a : ℂ) (j : ℤ) (x : ℝ) :
    Tendsto (fun p : ℕ × ℂ × ℝ => (p.1,p.2.1,entryTime C j p.1 p.2.2 p.2.1))
      (atTop ×ˢ 𝓝 (a,x)) (atTop ×ˢ 𝓝 (a,loopClock b x + a + j)) := by
  have hh : Tendsto (fun p : ℕ × ℂ × ℝ => p.2.1) (atTop ×ˢ 𝓝 (a,x)) (𝓝 a) :=
    continuousAt_fst.tendsto.comp tendsto_snd
  exact tendsto_fst.prodMk (hh.prodMk_nhds (((h.clock_limit a x).add hh).add_const (j:ℂ)))

theorem LogMotion.exit_limit (h : LogMotion E b C) (ht : Tendsto (uncurry B₁) (nearby a) (𝓝 c))
    (i : ℕ) (x : ℝ) :
    Tendsto (fun p : ℕ × ℂ × ℝ => (p.1,p.2.1,exitTime C B₁ i p.1 p.2.2 p.2.1))
      (atTop ×ˢ 𝓝 (a,x)) (atTop ×ˢ 𝓝 (a,loopClock b (-x) - c - i)) := by
  have hh : Tendsto (fun p : ℕ × ℂ × ℝ => p.2.1) (atTop ×ˢ 𝓝 (a,x)) (𝓝 a) :=
    continuousAt_fst.tendsto.comp tendsto_snd
  have he : Tendsto (fun p : ℕ × ℂ × ℝ => (p.1,p.2.1,-p.2.2))
      (atTop ×ˢ 𝓝 (a,x)) (atTop ×ˢ 𝓝 (a,-x)) :=
    tendsto_fst.prodMk (hh.prodMk_nhds (continuousAt_snd.tendsto.comp tendsto_snd).neg)
  exact tendsto_fst.prodMk (hh.prodMk_nhds ((((h.clock_limit a (-x)).comp he).sub
    (ht.comp (tendsto_fst.prodMk hh))).sub_const (i:ℂ)))

end LeanLibrary.EscapePaths
