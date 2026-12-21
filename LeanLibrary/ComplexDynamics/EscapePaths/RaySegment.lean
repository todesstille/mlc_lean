module

public import LeanLibrary.ComplexDynamics.EscapePaths.RayExits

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


def baseSegment (r : ℝ) (t : J) : ℂ := -((4/r + t.val*(4/r)^2/4:ℝ):ℂ)

theorem base_segment_time (hr : 0 < r) (t : J) :
    ‖reverseTime (normalizedCoeff Qzero) (baseSegment r t) - (r:ℂ)‖ ≤ 1 := by
  have ht := t.property.1
  have hu : 0 < r + t.val := by linarith
  have hv : (r:ℂ) + (t.val:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : reverseTime (normalizedCoeff Qzero) (baseSegment r t) - (r:ℂ) =
      -((r*t.val/(r+t.val):ℝ):ℂ) := by
    rw [reverseTime,base_coefficient,baseSegment]
    push_cast
    field_simp
    ring
  rw [he,norm_neg,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ hu).mpr (by nlinarith [t.property.2])

theorem base_segment_ray (hr : 0 < r) (t : J) : baseSegment r t ∈ baseRay := by
  have ht := t.property.1
  exact ⟨_,show 0 < 4/r + t.val*(4/r)^2/4 by positivity,rfl⟩

theorem base_segment_end (r : ℝ) : Q₀ (baseSegment r 0) = baseSegment r 1 := by
  simpa only [baseSegment,show (0:J).val = (0:ℝ) from rfl,show (1:J).val = (1:ℝ) from rfl,zero_mul,zero_div,
    add_zero,one_mul] using base_forward (4/r)

theorem base_segment (h : PassageCharts Q₀ D₀ Y U L (normalizedCoeff Qzero)) :
    ∃ f : J → ℂ, Continuous f ∧ (∀ t, f t ∈ outlet L) ∧ f 1 = f 0 + 1 ∧
      ∀ t, Y (f t) ∈ baseRay := by
  obtain ⟨ε,hε,he⟩ := h.sector
  obtain ⟨n,hs,hn⟩ := (he.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1/ε)))).exists
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hb : 1 ≤ ε*(n:ℝ) := by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hn).le
  have hc : Continuous (baseSegment n) := by unfold baseSegment; fun_prop
  obtain ⟨f,hf,hV,h₁,hf'⟩ := PassageLimit.parametrize_of_inj
    (isOpen_lt continuous_re continuous_const) h.outgoing h.univalent hc (base_segment_end n)
    (fun t => hs _ (by
      obtain ⟨x,hx,he⟩ := base_segment_ray hn' t
      rw [he]; exact neg_ne_zero.mpr (ofReal_ne_zero.mpr hx.ne'))
      ((base_segment_time hn' t).trans hb))
  exact ⟨f,hf,hV,h₁,fun t => (show (Y ∘ f) t ∈ baseRay by rw [hf']; exact base_segment_ray hn' t)⟩

end LeanLibrary.EscapePaths
