module

public import LeanLibrary.ComplexDynamics.EscapePaths.Passage

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open scoped ComplexConjugate
open LeanLibrary.SectorReflection

local notation "Q" => quadraticMap (1/4)
variable {Y E : ℂ → ℂ}

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
open LeanLibrary.TransitPullback
local notation "tip" => (-(1/2) : ℂ)

open LeanLibrary.NearParabolicFamily LeanLibrary.MarkedStrip LeanLibrary.InouShishikuraDomain LeanLibrary.QuadraticClock
variable {Z : ℂ → ℂ} {b : ℤ}

local notation "east" => Filter.comap Complex.re atTop
variable {G : ℂ → ℂ}

variable {X X' : ℂ → ℂ}

/-- Right inverses extending the same sheet give the same analytic
formula wherever their right half-planes overlap. -/
theorem RightInverse.unique (h : RightInverse F D Y X c r)
    (h' : RightInverse F D Y X' a R) : EqOn X X' (far (max r R)) := by
  have hr : far (max r R) ⊆ far r := fun x hz => (max_lt_iff.mp (show max r R < x.re from hz)).1
  have hR : far (max r R) ⊆ far R := fun x hz => (max_lt_iff.mp (show max r R < x.re from hz)).2
  let z : ℂ := ↑(max r R + 1) + I
  have hz : z ∈ far (max r R) ∩ high 0 := by
    simp [z,far,high]
    constructor <;> linarith [le_max_left r R,le_max_right r R]
  apply (h.hol.mono hr).eqOn_of_preconnected_of_eventuallyEq
    (h'.hol.mono hR) (far_convex _).isPreconnected hz.1
  filter_upwards [((far_open _).inter (high_open _)).mem_nhds hz] with w hw
  exact (h.agree ⟨hr hw.1,hw.2⟩).trans (h'.agree ⟨hR hw.1,hw.2⟩).symm

theorem RightInverse.formula (h : RightInverse lower lowerDomain Y X c r)
    (i : Inverse lower lowerDomain Y) :
    ∃ (b : ℤ) (G : ℂ → ℂ), trace (G tip) = tip ∧ deriv trace (G tip) ≠ 0 ∧
      AnalyticAt ℂ G tip ∧ (∀ᶠ z in 𝓝 tip, trace (G z) = z) ∧ c = conj (turn (G tip)) ∧
      ∀ {Z}, Parametrization Qzero Z →
        ∃ R ≥ r, far R ⊆ rightSide b ∧ EqOn X (mirror (turn ∘ throughTip G Z b)) (far R) := by
  obtain ⟨b,G,ht,hd,hg,hr,hm⟩ := i.right_formula
  obtain ⟨_,_,_,_,_,hZ⟩ := parabolic_strip (show Qzero ∈ baseClass from Or.inl rfl)
  obtain ⟨_,_,h'⟩ := hm hZ
  refine ⟨b,G,ht,hd,hg,hr,tendsto_nhds_unique (h.lands.shift_limit 0) (h'.lands.shift_limit 0),?_⟩
  intro Z hZ'
  obtain ⟨R,hR,hh⟩ := hm hZ'
  exact ⟨max r R,le_max_left _ _,fun x hz => hR (max_lt_iff.mp (show max r R < x.re from hz)).2,h.unique hh⟩

end LeanLibrary.EscapePaths
