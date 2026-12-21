module

public import LeanLibrary.ComplexDynamics.EscapePaths.PeriodEnd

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

open TauCeti
variable {σ : J → J}

theorem EndCharts.wind (h : EndCharts F D) (s : Sheet F D) (d : DisksAt F D 1)
    (hd : IsPreconnected D) (p : BoundaryLoop D b) : Turns F D b := by
  apply p.connected_turns s d hd
  have hl : ∀ Y, Inverse F D Y → ∃ c ∉ D, Lands Y c := by
    intro Y hi
    obtain ⟨X,c,r,hc,hx⟩ := h hi
    exact ⟨c,hc,hx.lands⟩
  apply s.transfer_of_inj d (fun b => b.univalent_of_period s (fun _ => b.end_period s hl)) hl
  intro Y c hi ht
  obtain ⟨X,w,r,_,hx⟩ := h hi
  rw [tendsto_nhds_unique (ht.shift_limit 0) (hx.lands.shift_limit 0)]
  exact ⟨X,r,hx⟩

/-- No Jordan boundary, puncture exclusion or invariant arc is needed
as an input to the crossing of an actual generated stage. -/
theorem StageLimit.connected_crossing (h : StageLimit f₀ g S) (s : Sheet F D)
    (hd : DisksAt F D 1) (hj : IsPreconnected D) (he : EndCharts F D)
    (p : BoundaryLoop D b) (hg : Family F D G) (h₀ : Matches f₀ G)
    (hn : ∀ z ∈ D, z ≠ 0 → F z ≠ 0)
    (hr : Reads F D G (fun n => (f₀ n).escapingSet))
    (hw : TargetMotion (fun n => (f₀ n).escapingSet) (target ∘ b) W)
    (hm : Meets W W 0 1)
    (ht : Tracks F D G (fun n => (f₀ n).escapingSet) (b 0) W) :
    ∃ B ≥ 2, ∀ᶠ n in atTop, Crossing (f₀ n).phase B := by
  obtain ⟨q,hi,hq⟩ := h.arc s hd hg h₀
  obtain ⟨hu,hc⟩ := h.transfer s hg h₀
  have hp : Perturbation F D (normalizedCoeff g) G (fun n => (f₀ n).escapingSet) b W := by
    refine ⟨hg,hr,hw,hm,ht,?_⟩
    intro a ha
    apply h.ordinary s hd hg h₀ hn hr
    rcases ha with rfl|rfl
    · exact turn_one_iff.mpr ⟨-1,by norm_num⟩
    exact turn_one_iff.mpr ⟨1,by norm_num⟩
  exact hp.crossing s hd hj hc (hu ▸ one_ne_zero) he hi hq p
    (he.wind s hd hj p) (Stage.physical h.large)

end LeanLibrary.EscapePaths
