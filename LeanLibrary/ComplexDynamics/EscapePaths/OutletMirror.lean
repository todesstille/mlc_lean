module

public import LeanLibrary.ComplexDynamics.EscapePaths.LeftOutlet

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


theorem mirror_repeller (h : Repeller (mirror F) g C₀) :
    Repeller F (mirror g) C₀ := by
  have hm (w) (hw : w ∈ outlet C₀) : conj w ∈ outlet C₀ := by
    simpa [outlet] using hw
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro w hw
    have hh := (h.regular _ (hm w hw)).star_star
    change AnalyticAt ℂ (mirror g) (conj (conj w)) at hh
    rwa [starRingEnd_self_apply] at hh
  · intro z hz w hw he
    exact (starRingEnd ℂ).injective (h.injective (hm _ hz) (hm _ hw)
      ((starRingEnd ℂ).injective he))
  · intro w hw
    simpa [mirror] using h.omits _ (hm _ hw)
  intro w hw hv
  have ht := h.abel _ (hm _ hw) (by simpa using hm _ hv)
  simpa only [mirror,starRingEnd_self_apply,map_add,map_one] using congrArg (conj : ℂ → ℂ) ht

theorem Canonical.access (h : Canonical e F U g) (hb : Based F S) :
    ∃ w, Tendsto (fun n : ℕ => g (w-n)) atTop (𝓝 0) := by
  obtain ⟨j,Z,ht⟩ := h.trace
  let v : ℂ := ⟨3/2,e.profile.H+1⟩
  have hv : v ∈ OutgoingRigidity.sectionAt e.profile.H := by
    change 1 < (3:ℝ)/2 ∧ (3:ℝ)/2 < 2 ∧ e.profile.H < e.profile.H+1
    norm_num
  refine ⟨Z v,outlet_zero hb.base h.repeller ?_⟩
  filter_upwards [eventually_ge_atTop j] with n hn
  exact (ht.returns v hv n hn).2 0 (Nat.zero_le _)

theorem mirror_access (ht : Tendsto (fun n : ℕ => g (w-n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => mirror g (conj w-n)) atTop (𝓝 0) := by
  simpa [mirror,comp_def] using continuous_conj.continuousAt.tendsto.comp ht

theorem out_mirror (g : ℂ → ℂ) : outValue (mirror g) = mirror (outValue g) := by
  ext z : 1
  simp [outValue,mirror,ReflectedLift.value_real]

theorem StageLimit.repeller (h : StageLimit f₂ g₂ S₂) (hp : ParentGerm f₂ F) (hb : Based F S) :
    ∃ g, Repeller F g (1-e.loss) ∧ (∃ w, Tendsto (fun n : ℕ => g (w-n)) atTop (𝓝 0)) ∧
      OutletLimit f₂ (outValue g) := by
  rcases (f₂ 0).sign_direction with hs|hs
  · obtain ⟨U,hu⟩ := RegularOrbit.reference_exists hb.base
    obtain ⟨g,hg⟩ := canonical_exists e hb hu
    exact ⟨g,hg.repeller,hg.access hb,h.right_outlet hs hp hb hu hg⟩
  have hh := mirror_based hb
  obtain ⟨U,hu⟩ := RegularOrbit.reference_exists hh.base
  obtain ⟨g,hg⟩ := canonical_exists e hh hu
  obtain ⟨w,hw⟩ := hg.access hh
  exact ⟨mirror g,mirror_repeller hg.repeller,⟨_,mirror_access hw⟩,
    by rw [out_mirror]; exact h.left_outlet hs hp hb hu hg⟩

end LeanLibrary.EscapePaths
