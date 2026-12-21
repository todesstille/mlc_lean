module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReadingBand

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

/-- The nonzero hypothesis concerns the actual two points only. -/
def FullRead (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ) : Prop :=
  ∀ t : ℂ, ∀ z ∈ D, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (t,z),
    p.2.2 ≠ 0 → G p.1 p.2 ≠ 0 →
      (p.2.2 ∈ E p.1 p.2.1 ↔ G p.1 p.2 ∈ E p.1 p.2.1)

theorem FullRead.reads (h : FullRead D G E) (hg : Family F D G) : Reads F D G E := by
  intro t z hz hn hm
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2) (atTop ×ˢ 𝓝 (t,z)) (𝓝 z) :=
    continuous_snd.continuousAt.tendsto.comp tendsto_snd
  filter_upwards [h t z hz,ht.eventually (isOpen_ne.eventually_mem hn),
    (hg.limit _ _ hz).eventually (isOpen_ne.eventually_mem
      (mul_ne_zero (show turn t ≠ 0 from Complex.exp_ne_zero _) hm))]
      with p hp hx hy using hp hx hy

theorem FullRead.deep (h : FullRead D G E) (a : ℂ) : DeepRead D G E a := by
  intro M hm hc
  have hp : ∀ᶠ p in ((atTop : Filter ℕ) ×ˢ 𝓝 a) ×ˢ 𝓝ˢ M,
      p.2 ≠ 0 → G p.1.1 (p.1.2,p.2) ≠ 0 →
      (p.2 ∈ E p.1.1 p.1.2 ↔ G p.1.1 (p.1.2,p.2) ∈ E p.1.1 p.1.2) := by
    apply hc.mem_prod_nhdsSet_of_forall
    intro z hz
    have hu := h a z (hm hz)
    rw [nhds_prod_eq] at hu
    exact tendsto_prodAssoc.eventually hu
  obtain ⟨_,ha,_,hb,he⟩ := eventually_prod_iff.mp hp
  filter_upwards [ha] with q hq z hz using he hq (subset_of_mem_nhdsSet hb hz)

theorem Stage.local_full (hf : Divergent (fun n => (f₀ n).toFrame)) :
    FullRead (ball 0 (27/8)) (fun n => (f₀ n).localAction) (fun n => (f₀ n).escapingSet) := by
  intro t z hz
  filter_upwards [Stage.valid_reads hf t hz] with p hp _ _ using hp

/-- Only compact nonzero inputs are needed in order to extend the
test to a larger domain. The local part absorbs all depths at zero. -/
theorem Stage.extend_reads (hf : Divergent (fun n => (f₀ n).toFrame))
    (h : ∀ t : ℂ, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (t,(0:ℂ)),
      G p.1 p.2 = (f₀ p.1).localAction p.2)
    (hu : ∀ t : ℂ, ∀ z ∈ D, z ≠ 0 → ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (t,z),
      p.2.2 ≠ 0 → G p.1 p.2 ≠ 0 →
        (p.2.2 ∈ (f₀ p.1).escapingSet p.2.1 ↔ G p.1 p.2 ∈ (f₀ p.1).escapingSet p.2.1)) :
    FullRead D G (fun n => (f₀ n).escapingSet) := by
  intro t z hz
  rcases eq_or_ne z 0 with rfl|hn
  · filter_upwards [h t,Stage.valid_reads hf t
      (mem_ball_self (by norm_num : (0:ℝ) < 27/8))] with p hp hr _ _
    rwa [hp]
  exact hu _ _ hz hn

end LeanLibrary.EscapePaths
