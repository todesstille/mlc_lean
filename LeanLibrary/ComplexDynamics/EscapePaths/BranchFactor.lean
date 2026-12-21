module

public import LeanLibrary.ComplexDynamics.EscapePaths.SheetSign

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

variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Λₙ : ℕ → ℂ × ℂ → ℂ} {Xₙ : ℕ → ℂ → ℂ → ℂ}

variable {M₂ : ℝ} {S₁ : Set ℂ}

local notation "east" => Filter.comap Complex.re atTop


/-- Formula (5b) for the actual logarithm anchored in the perturbed
chart. Its branch is fixed by the specified second inverse. -/
theorem FullBranch.factor (h : FullBranch F D U A Z η₀ r R v)
    (hc : PassageCharts F D Y U L A₀) (hU : InletDecay U)
    (hf : Sheet F D) (hd : deriv F 0 ≠ 0) (hs : s = 1 ∨ s = -1)
    (hx : FixedLog U X inlet) :
    ∃ T g, LogSheet F D g s (-s) T ∧ ∀ᶠ z in east, Z z = g (s * X (z+1)) := by
  obtain ⟨δ,hδ,hi,T,hT,hh⟩ := hf.other_lift hd hs
  have hn : v ≠ 0 := by intro he; exact h.outside (he ▸ hf.inside)
  have he := (h.limit.sub hU.zero).eventually
    (isOpen_ne.mem_nhds (show v-0 ≠ 0 by simpa using hn))
  obtain ⟨B,hB⟩ := east_bound ((east_gt R).and ((east_log hx hU T).and
    (east_inlet (at_inlet.and ((hU.zero.eventually (ball_mem_nhds _ hδ)).and he)))))
  let I (z : ℂ) := s*X (z+1)
  have hu (z) (hz : z ∈ far B) : z+1 ∈ inlet := by simpa using inlet_succ (hB z hz).2.2.1 1
  have hl : MapsTo I (far B) (side (-s) T) := by
    intro z hz
    simpa [I] using side_of_neg hs (hB z hz).2.1 0
  have ho : far B ⊆ wing η₀ R := fun z hz => Or.inl (hB z hz).1
  have hq (z) (hz : z ∈ far B) : F (Z z) = target (X (z+1)) :=
    (h.value _ (ho hz)).trans (hx.projects _ (hu _ hz)).symm
  obtain ⟨u,hw⟩ : (far B).Nonempty := ⟨↑(B+1),by simp [far]⟩
  have hp : δ ≤ ‖Z u‖ := by
    by_contra! hlt
    have hu' := (hB _ hw).2.2
    exact hu'.2.2 (sub_eq_zero.mpr (hi (mem_closedBall_zero_iff.mpr hlt.le)
      (ball_subset_closedBall hu'.2.1) ((h.value _ (ho hw)).trans (hc.end_eq _ hu'.1).symm)))
  obtain ⟨g,hg,hgu⟩ := hh _ (hB _ hw).2.1 _ (h.inside (ho hw)) (hq _ hw) hp
  have ha : AnalyticOnNhd ℂ I (far B) := fun z hz =>
    analyticAt_const.fun_mul ((hx.regular _ (hu _ hz)).comp
      (f := fun z : ℂ => z+1) (analyticAt_id.fun_add analyticAt_const))
  have hm (z) (hz : z ∈ far B) : F (g (I z)) = F (Z z) := by
    rw [hg.right _ (hl hz),hq z hz,show s*I z = X (z+1) from signed_square hs _]
  have hq' : EqOn (g ∘ I) Z (far B) := by
    refine hf.agree_on (far_convex B).isPreconnected hw
      (hg.hol.continuousOn.comp ha.continuousOn hl)
      (h.hol.continuousOn.mono ho) (hg.inside.comp hl) (h.inside.mono_left ho)
      ?_ (fun _ hz => hm _ hz) hgu
    intro z hz
    rw [comp_apply,comp_apply,hg.right _ (hl hz)]
    exact side_regular hs hg.sign hT (hl hz)
  exact ⟨T,g,hg,(east_gt B).mono fun _ hz => (hq' hz).symm⟩

end LeanLibrary.EscapePaths
