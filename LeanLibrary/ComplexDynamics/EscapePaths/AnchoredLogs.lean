module

public import LeanLibrary.ComplexDynamics.EscapePaths.LogPanels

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


theorem LogPanels.panel_diff (h : LogPanels U₁ X₁ Λ₁ Z₁ R₁ S H₀)
    (ht : t ∈ S) (hz : z ∈ openPanel (R₁ t)) :
    AnalyticAt ℂ (liftDiff Λ₁ 2) (t,z) := by
  obtain ⟨r,hr,hu⟩ := exists_between (max_lt hz.2 (show 2 < R₁ t by linarith [h.wide _ ht]))
  have hp := h.domain.eventually_mem ht
  have he := (h.width.continuousAt (h.domain.mem_nhds ht)).eventually (lt_mem_nhds hu)
  refine liftDiff_analytic (openPanel_convex r) (openPanel_open r)
    (by simpa [openPanel] using (le_max_right _ _).trans_lt hr)
    ⟨hz.1,(le_max_left _ _).trans_lt hr⟩ ?_ ?_
  · filter_upwards [hp,he] with q hq hμ
    exact (h.logs _ hq).marked.cont.mono (fun _ hx => openPanel_in hx hμ.le)
  intro x hx
  have hw := openPanel_open r |>.eventually_mem hx
  apply ((h.panel t ht x ⟨hx.1,hx.2.trans hu⟩).div_const (c := criticalValue)).congr
  filter_upwards [continuousAt_fst.eventually (hp.and he),continuousAt_snd.eventually hw]
    with q hq hv
  exact (band_target (h.logs _ hq.1).marked (openPanel_in hv hq.2.le)).symm

def anchoredCone (Λ₁ Z₁ : ℂ → ℂ → ℂ) (p : ℂ × ℂ) := Z₁ p.1 p.2 - Λ₁ p.1 2

theorem LogPanels.cone_diff (h : LogPanels U₁ X₁ Λ₁ Z₁ R₁ S H₀)
    (ht : t ∈ S) (hz : z ∈ cone H₀) :
    AnalyticAt ℂ (anchoredCone Λ₁ Z₁) (t,z) := by
  obtain ⟨s,hs,hz'⟩ : ∃ s, (s = 1 ∨ s = -1) ∧ z ∈ cheek s H₀ := by
    rw [cheek_cover] at hz
    exact hz.elim (fun h => ⟨1,.inl rfl,h⟩) (fun h => ⟨-1,.inr rfl,h⟩)
  obtain ⟨u,hu,hu'⟩ := cheek_point H₀ hs
  have hp := h.domain.eventually_mem ht
  have hc := cheek_sub (H₀ := H₀) hs
  have hd : AnalyticAt ℂ (liftDiff Z₁ u) (t,z) := by
    refine liftDiff_analytic (cheek_convex _ _) (cheek_open _ _) hu hz'
      (hp.mono fun _ hh => (h.logs _ hh).lifted.regular.continuousOn.mono hc) ?_
    intro x hx
    apply ((h.extension _ ht _ (hc hx)).div_const (c := criticalValue)).congr
    filter_upwards [continuousAt_fst.eventually hp,
      continuousAt_snd.eventually ((cheek_open _ _).eventually_mem hx)] with p hq hv
    exact ((h.logs _ hq).lifted.projects _ (hc hv)).symm
  have hu₀ : u ∈ openPanel (R₁ t) := by
    change u.re = 2 at hu'
    exact ⟨by linarith,by linarith [h.wide t ht]⟩
  have ha := (h.panel_diff ht hu₀).comp (x := (t,z)) (f := fun p : ℂ × ℂ => (p.1,u))
    (analyticAt_fst.prod analyticAt_const)
  apply (hd.fun_add ha).congr
  filter_upwards [continuousAt_fst.eventually hp] with p hq
  simp only [liftDiff,comp_apply,anchoredCone,(h.logs _ hq).aligned ⟨hc hu,hu'⟩]
  ring

end LeanLibrary.EscapePaths
