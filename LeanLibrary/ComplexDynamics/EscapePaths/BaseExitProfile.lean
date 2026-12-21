module

public import LeanLibrary.ComplexDynamics.EscapePaths.EntryAlignment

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


/-- The physical coordinates still have their original orientation.
Only the values on the cylinder use the sign s. -/
structure ExitProfile (D : Set ℂ) (E : ℕ → ℂ → Set ℂ) (b : J → ℂ) (s : ℂ)
    (Yₙ : ℕ → ℂ × ℂ → ℂ) (Y : ℂ → ℂ) : Prop where
  edge : ∀ᶠ i : ℕ in atTop, ∀ x : ℝ, 0 ≤ x →
    let w := loopClock b (-x) - i
    (∀ a, Flow (a,w) Yₙ (Y w)) ∧ Y w ∉ D
  join : ∀ᶠ i : ℕ in atTop, DirectJoin D E (target (s*b 0)) Yₙ (b 0-i)

theorem FirstOutlet.departures (h : FirstOutlet f₅ Y)
    (hc : PassageCharts Q₀ D₀ Y (outValue U) (-e.loss) A₀)
    (hu : MarkedStrip.Parametrization Qzero U)
    (hs : TipSection Q₀ D₀ Y (-e.loss) Z 4 δ k)
    (hm : MovingSection baseAction (fun n => (f₅ n).repelling) baseExterior
      (fun n => (f₅ n).angle) k Z (ball 4 r) Zₙ)
    (hr : 0 < r) (hd : r ≤ δ) (hb : Continuous b)
    (he : ∀ t, ∃ w ∈ outlet (-e.loss), runsAway Q₀ (Y w) ∧ b t = w)
    (hx : ∀ w ∈ outlet (-e.loss), 4-Y w ∈ ball 4 r → ∀ a,
      Flow (a,w) (firstExit f₅ Zₙ) (tipProjection Z (f₅ 0).direction 0 (4-Y w))) :
    ExitProfile (FirstPortSet Y U (-e.loss) (f₅ 0).direction)
      (fun n => (f₅ n).escapingSet) b (f₅ 0).direction (firstExit f₅ Zₙ)
        (fun w => tipProjection Z (f₅ 0).direction 0 (4-Y w)) := by
  have hh : ∀ᶠ i : ℕ in atTop, ∀ x : ℝ, 0 ≤ x →
      let w := loopClock b (-x)-i
      w ∈ outlet (-e.loss) ∧ runsAway Q₀ (Y w) ∧ 4-Y w ∈ ball 4 r := by
    filter_upwards [hc.loop_left hb 0 hr] with i hi x hx'
    have hm' := hi x hx'
    simp only [sub_zero] at hm'
    refine ⟨hm'.1,?_,by simpa only [mem_ball,dist_eq_norm,sub_right_comm (4:ℂ) _ 4,
      sub_self,zero_sub,norm_neg] using hm'.2⟩
    obtain ⟨t,n,_,ht⟩ := loopClock_neg b hx' 0 i
    simp only [sub_zero] at ht
    obtain ⟨w,hw,hv,ht'⟩ := he t
    rw [ht,ht']
    exact hc.toAbelPair.retreat_runs hw hv _
  constructor
  · filter_upwards [hh] with i hi x ht
    obtain ⟨hw,hz,hv⟩ := hi x ht
    exact ⟨hx _ hw hv,hs.escape hc.toAbelPair hu h.sign (ball_subset_ball hd hv)
      (base_swap_runs hz)⟩
  filter_upwards [hh] with i hi
  have hp := hi 0 le_rfl
  simp only [neg_zero,loopClock_zero] at hp
  have ht := h.terminal hc hu hs hm hd hp.1 hp.2.1 hp.2.2
  have heq : target ((f₅ 0).direction*(b 0-i)) = target ((f₅ 0).direction*b 0) := by
    simpa using signed_minus (c := 0) h.sign (b 0) i
  rw [heq] at ht
  exact ht

end LeanLibrary.EscapePaths
