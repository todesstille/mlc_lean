module

public import LeanLibrary.ComplexDynamics.EscapePaths.CompactReading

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

open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.EndMultiplier
open LeanLibrary.MarkedAtlas LeanLibrary.PhysicalFlight LeanLibrary.HighTransit
open LeanLibrary.CylinderEnd LeanLibrary.LiftSeam LeanLibrary.PerturbedAtlas
open LeanLibrary.SectorAtlas
open LeanLibrary.CubicLog LeanLibrary.ModelCollar LeanLibrary.DeckTransit
variable {H₁ D₁ r₁ : ℝ} {T₁ φ₁ : ℂ → ℂ}


theorem StageLimit.extract_start (h : StageLimit f₀ g S) (ho : OffsetLimit f₀ c)
    (hn : v ≠ 0) (hh : ∀ᶠ n in atTop,
      Overlap (f₀ n) (frozen G n ((f₀ n).angle 0)) 0 v (x n) (y n)) :
    ∃ w φ, StrictMono (φ : ℕ → ℕ) ∧ Tendsto (x ∘ φ) atTop (𝓝 w) ∧
      w ∈ outlet (-o.loss) ∧ target ((f₀ 0).direction*w+c) = v := by
  have ht : Tendsto (fun n : ℕ => (n,(0:ℂ))) atTop (nearby 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  have h₁ : ∀ᶠ n in atTop, |(x n).re| ≤ 10006*(o.steps:ℝ)+1+|o.loss| := by
    filter_upwards [hh] with n he
    exact abs_le.mpr ⟨by linarith [he.low,abs_nonneg o.loss],
      by linarith [he.gap,neg_le_abs o.loss,Nat.cast_nonneg (α := ℝ) o.steps]⟩
  have h₂ : Tendsto (fun n => target ((f₀ 0).direction*x n+(f₀ n).offset 0)) atTop (𝓝 v) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hh] with i hi
    rw [← h.orientation i,hi.input]
  have h₃ := (ho 0).comp ht
  simp only [comp_def] at h₃
  obtain ⟨w,φ,hφ,hx,he⟩ := projected_sequence (f₀ 0).sign_direction h₁ h₃ h₂ hn
  have hb : w.re ≤ -o.loss-2 := le_of_tendsto
    (continuous_re.continuousAt.tendsto.comp hx)
    ((hφ.tendsto_atTop.eventually hh).mono fun _ hv => hv.gap)
  exact ⟨w,φ,hφ,hx,show w.re < -o.loss by linarith,he⟩

theorem StageLimit.extract_end (h : StageLimit f₀ g S) (hv : v ∈ ball (0:ℂ) (27/8))
    (hn : v ≠ 0) (hh : ∀ᶠ n in atTop,
      Overlap (f₀ n) (frozen G n ((f₀ n).angle 0)) 0 v (x n) (y n)) :
    ∃ z φ, StrictMono (φ : ℕ → ℕ) ∧ Tendsto (y ∘ φ) atTop (𝓝 z) ∧
      z ∈ EscapePaths.inlet ∧ target ((f₀ 0).direction*z) = normalizeValue g v := by
  have h₁ : ∀ᶠ n in atTop, |(y n).re| ≤ 2 := by
    filter_upwards [hh] with n he
    exact abs_le.mpr ⟨by linarith [he.band.1],he.band.2⟩
  have h₂ : Tendsto (fun n => target ((f₀ 0).direction*y n+0)) atTop
      (𝓝 (normalizeValue g v)) := by
    apply (h.core_limit hv).congr'
    filter_upwards [hh] with i hi
    rw [add_zero,← h.orientation i,hi.output]
  obtain ⟨z,φ,hφ,hy,he⟩ := projected_sequence (f₀ 0).sign_direction h₁
    (y := fun _ => 0) tendsto_const_nhds h₂ (core_ne h.based hv hn)
  have hb : 1 ≤ z.re := ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hy)
    ((hφ.tendsto_atTop.eventually hh).mono fun _ hv => hv.band.1)
  exact ⟨z,φ,hφ,hy,show 0 < z.re by linarith,by rwa [add_zero] at he⟩

end LeanLibrary.EscapePaths
