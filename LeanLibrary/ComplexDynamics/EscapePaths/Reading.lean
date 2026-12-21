module

public import LeanLibrary.ComplexDynamics.EscapePaths.Perturb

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

/-- One-step compatibility of the escape predicate on regular compact
sets (5). In particular there is no assertion at a boundary point. -/
def Reads (F : ℂ → ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) : Prop :=
  ∀ t : ℂ, ∀ z ∈ D, z ≠ 0 → F z ≠ 0 →
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (t,z),
      p.2.2 ∈ E p.1 p.2.1 ↔ G p.1 p.2 ∈ E p.1 p.2.1

def markedRegion (F : ℂ → ℂ) (D : Set ℂ) (k : ℕ) :=
  {z ∈ phaseDomain F D k | phaseMark F k z ≠ 0}

theorem Sheet.marked_open (s : Sheet F D) (k : ℕ) : IsOpen (markedRegion F D k) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  exact ((s.phase_open k).eventually_mem hz.1).and
    ((s.phase_analytic k z hz.1).continuousAt.eventually (eventually_ne_nhds hz.2))

theorem Reads.orbit (h : Reads F D G E) (s : Sheet F D) (hg : Family F D G)
    (hu : u ∈ markedRegion F D k) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 u,
      turn p.2 ∈ E p.1 p.2 ↔ moved G k p.1 p.2 ∈ E p.1 p.2 := by
  induction k with
  | zero => exact Eventually.of_forall fun _ => Iff.rfl
  | succ k ih =>
    have hv : phaseMark F k u ∈ D := hu.1 k (Nat.lt_succ_self _)
    have hn : F (phaseMark F k u) ≠ 0 := by
      intro he
      apply hu.2
      change turn u * F (phaseMark F k u) = 0
      rw [he,mul_zero]
    have hn' : phaseMark F k u ≠ 0 := by
      intro he
      exact hn (he.symm ▸ s.fixed)
    have ha : u ∈ markedRegion F D k :=
      ⟨fun i hi => hu.1 i (Nat.lt_succ_of_lt hi),hn'⟩
    have ht := tendsto_fst.prodMk (tendsto_snd.prodMk_nhds (hg.marks ha.1).2)
    filter_upwards [ih ha,ht.eventually (h u _ hv hn' hn)] with p hp hh using hp.trans hh

theorem Reads.compact (h : Reads F D G E) (s : Sheet F D) (hg : Family F D G)
    (hc : IsCompact K) (hk : K ⊆ markedRegion F D k) :
    ∀ᶠ n in atTop, ∀ z ∈ K, turn z ∈ E n z ↔ moved G k n z ∈ E n z :=
  on_compact hc (fun _ hz => h.orbit s hg (hk hz))

end LeanLibrary.EscapePaths
