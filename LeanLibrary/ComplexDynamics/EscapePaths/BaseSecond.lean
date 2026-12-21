module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReadAtTip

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


def atFlight (Yₙ : ℕ → ℂ × ℂ → ℂ) (B : ℕ → ℂ → ℂ) (n : ℕ) (p : ℂ × ℂ) :=
  Yₙ n (p.1,p.2+B n p.1)

theorem Flow.swap_four (h : Flow ξ Yₙ v) : Flow ξ (fun n p => 4-Yₙ n p) (4-v) := by
  refine ⟨?_,h.lim.const_sub 4⟩
  filter_upwards [h.hol] with p hp using analyticAt_const.fun_sub hp

theorem OriginInlet.second (hi : OriginInlet f₄ U)
    (hf : Divergent (fun n => (f₄ n).child.toFrame)) (a : ℂ) (hz : z ∈ inlet) :
    SecondAt baseAction (fun n => (f₄ n).attracting) (fun n => (f₄ n).second)
      (fun n => (f₄ n).angle) a z (4-U z) := by
  have hh : Flow (a,z) (fun n => (f₄ n).attracting) (U z) :=
    ⟨(hi.family hf a).analytic _ hz,(hi.family hf a).limit _ hz⟩
  refine ⟨hh.swap_four,?_⟩
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1,p.2.2+1))
      (atTop ×ˢ 𝓝 (a,z)) (atTop ×ˢ 𝓝 (a,z+1)) :=
    tendsto_fst.prodMk ((continuousAt_fst.tendsto.comp tendsto_snd).prodMk_nhds
      ((continuousAt_snd.tendsto.comp tendsto_snd).add_const 1))
  have hz' : z+1 ∈ inlet := by simpa using inlet_succ hz 1
  filter_upwards [Origin.early_band hf a (show 0 < z.re from hz),
    ht.eventually (Origin.early_band hf a (show 0 < (z+1).re from hz'))] with p hp hu
  rw [Origin.second,base_swap]
  exact (hp.abel hu).symm

theorem Origin.second_return (f : Origin o) (p : ℂ × ℂ) :
    f.second (p.1,p.2+f.flight p.1) = 4-f.repelling p := by
  simp only [second,attracting,repelling,endTime,add_right_comm p.2 (f.flight p.1) 1]

theorem MovingOutlet.second_exit (ho : MovingOutlet Y (outlet (-o.loss)) baseAction
    baseExterior E₁ (fun n => (f₄ n).repelling) B B₁ s c)
    (a : ℂ) (hw : w ∈ outlet (-o.loss)) :
    Flow (a,w) (atFlight (fun n => (f₄ n).second) (fun n => (f₄ n).flight)) (4-Y w) ∧
    ∀ n : ℕ, ∀ p : ℂ × ℂ,
      baseAction n (B n p.1,atFlight (fun n => (f₄ n).second) (fun n => (f₄ n).flight) n p) =
        baseAction n (B n p.1,(f₄ n).repelling p) := by
  have ht : Flow (a,w) (fun n => (f₄ n).repelling) (Y w) :=
    ⟨(ho.chart a).analytic _ hw,(ho.chart a).limit _ hw⟩
  have he : atFlight (fun n => (f₄ n).second) (fun n => (f₄ n).flight) =
      fun n p => 4-(f₄ n).repelling p := funext fun _ => funext (Origin.second_return _)
  rw [he]
  exact ⟨ht.swap_four,fun _ _ => base_swap ..⟩

end LeanLibrary.EscapePaths
