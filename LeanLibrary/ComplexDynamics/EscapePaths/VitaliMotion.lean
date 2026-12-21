module

public import LeanLibrary.ComplexDynamics.EscapePaths.VitaliPatch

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


def UniformPatch (Yₙ : ℕ → ℂ × ℂ → ℂ) (V : Set ℂ) (a : ℂ) (R : ℝ) :=
  ∀ᶠ p in nearby a, ∀ z ∈ V, AnalyticAt ℂ (Yₙ p.1) (p.2,z) ∧ ‖Yₙ p.1 (p.2,z)‖ ≤ R

theorem UniformPatch.slice (h : UniformPatch Yₙ V a R)
    {q : ℕ → ℕ × ℂ} (ht : Tendsto q atTop (nearby a)) :
    ∀ᶠ n in atTop, AnalyticOnNhd ℂ (fun z => Yₙ (q n).1 ((q n).2,z)) V ∧
      ∀ z ∈ V, ‖Yₙ (q n).1 ((q n).2,z)‖ ≤ R := by
  filter_upwards [ht.eventually h] with n hn
  exact ⟨fun z hz => (hn _ hz).1.comp (f := fun z => ((q n).2,z))
    (analyticAt_const.prod analyticAt_id),fun _ hz => (hn _ hz).2⟩

theorem UniformPatch.propagate (h : UniformPatch Yₙ V a R)
    (ho : IsOpen V) (hc : IsPreconnected V)
    (hu : IsOpen D) (hm : D ⊆ V) (hw : w ∈ D)
    (ha : AnalyticOnNhd ℂ F V)
    (hl : ∀ z ∈ D, Flow (a,z) Yₙ (F z)) (hz : z ∈ V) :
    Flow (a,z) Yₙ (F z) := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,z)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have he : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2)
      (atTop ×ˢ 𝓝 (a,z)) (𝓝 z) := continuousAt_snd.tendsto.comp tendsto_snd
  refine ⟨?_,tendsto_iff_seq_tendsto.mpr ?_⟩
  · filter_upwards [ht.eventually h,he.eventually (ho.eventually_mem hz)] with p hp hx
    exact (hp _ hx).1
  intro b hb
  have hh := ht.comp hb
  have hd := h.slice hh
  have hl' (u : ℂ) (hu' : u ∈ D) :
      Tendsto (fun i => Yₙ (b i).1 ((b i).2.1,u)) atTop (𝓝 (F u)) :=
    (hl u hu').lim.comp (show Tendsto (fun i => ((b i).1,(b i).2.1,u))
      atTop (atTop ×ˢ 𝓝 (a,u)) from
      (tendsto_fst.comp hh).prodMk ((tendsto_snd.comp hh).prodMk_nhds tendsto_const_nhds))
  have hh' := patch_converges ho hc hu hm hw ha hd hl' _ hz
  exact hh'.limit.eval (u := id) tendsto_id (he.comp hb)

end LeanLibrary.EscapePaths
