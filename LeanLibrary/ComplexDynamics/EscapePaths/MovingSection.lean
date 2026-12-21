module

public import LeanLibrary.ComplexDynamics.EscapePaths.IdentityInverse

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


def rewind (G Tₙ : ℕ → ℂ × ℂ → ℂ) (B : ℕ → ℂ → ℂ)
    (k : ℕ) (Z : ℂ → ℂ) (n : ℕ) (p : ℂ × ℂ) :=
  (frozen G n (B n p.1))^[k] (Tₙ n (p.1,Z p.2))

theorem TipSection.rewind (h : TipSection F D Y L Z v δ k)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c)
    (hs : F 0 = 0) (hg : RootFamily 0 F D G) (hr : Reads F D G E)
    (a : ℂ) (hz : z ∈ ball v δ) (hn : z ≠ 0) :
    Flow (a,z) (EscapePaths.rewind G Tₙ B k Z) z ∧
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z),
      Tₙ q.1 (q.2.1,Z q.2.2) ∈ E q.1 (B q.1 q.2.1) ↔
      EscapePaths.rewind G Tₙ B k Z q.1 q.2 ∈ E q.1 (B q.1 q.2.1) := by
  have ht := (ho.chart a)
  have he : Flow (a,Z z) Tₙ (Y (Z z)) :=
    ⟨ht.analytic _ (h.inside hz),ht.limit _ (h.inside hz)⟩
  have hw : Flow (a,z) (fun _ q => Z q.2) (Z z) := by
    have hu : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2) (atTop ×ˢ 𝓝 (a,z)) (𝓝 z) :=
      continuousAt_snd.tendsto.comp tendsto_snd
    refine ⟨?_,(h.hol _ hz).continuousAt.tendsto.comp hu⟩
    filter_upwards [hu.eventually (isOpen_ball.eventually_mem hz)] with p hp
    exact (h.hol _ hp).comp (f := Prod.snd) analyticAt_snd
  exact (h.history _ hz).flow hs hg hr hn
    (Flow.cast (ho.parent a) (ho.hol a) z) ((phase_flow _ _).apply hw he)

/-- The inverse is normalized by its limiting clock. It takes the
specified k parent steps even when its target is outside the domain. -/
structure MovingSection (G Tₙ : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ)
    (B : ℕ → ℂ → ℂ) (k : ℕ) (Z : ℂ → ℂ) (V : Set ℂ)
    (Zₙ : ℕ → ℂ × ℂ → ℂ) : Prop where
  chart : ∀ a z, z ∈ V → Flow (a,z) Zₙ (Z z)
  steps : ∀ a z, z ∈ V → ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z),
    (frozen G p.1 (B p.1 p.2.1))^[k] (Tₙ p.1 (p.2.1,Zₙ p.1 p.2)) = p.2.2 ∧
    (Tₙ p.1 (p.2.1,Zₙ p.1 p.2) ∈ E p.1 (B p.1 p.2.1) ↔ p.2.2 ∈ E p.1 (B p.1 p.2.1))

theorem TipSection.move (h : TipSection F D Y L Z v δ k)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c)
    (hs : F 0 = 0) (hg : RootFamily 0 F D G) (hr : Reads F D G E) (hv : v ≠ 0) :
    ∃ r > 0, r ≤ δ ∧ ∃ Zₙ, MovingSection G Tₙ E B k Z (ball v r) Zₙ := by
  let r := min δ ‖v‖ / 4
  have h₀ : 0 < r := by have := h.pos; have := norm_pos_iff.mpr hv; unfold r; positivity
  have hd : 3*r < δ := by unfold r; linarith [min_le_left δ ‖v‖,h.pos]
  have hv' : 3*r ≤ ‖v‖ := by unfold r; linarith [min_le_right δ ‖v‖,norm_nonneg v]
  have hh (a z : ℂ) (hz : z ∈ ball v (3*r)) :=
    h.rewind ho hs hg hr a (ball_subset_ball hd.le hz) (by
      rintro rfl
      have ht := mem_ball.mp hz
      rw [dist_zero_left] at ht
      linarith)
  let H := EscapePaths.rewind G Tₙ B k Z
  have hi (a : ℂ) : RootFamily a id (ball v (3*r)) H :=
    ⟨fun z hz => (hh a z hz).1.hol,fun z hz => (hh a z hz).1.lim⟩
  let P := lookup H v r
  refine ⟨r/2,by positivity,by linarith,fun n q => Z (P n q),?_,?_⟩
  · intro a z hz
    obtain ⟨hu,_⟩ := (hi a).lookup_flow h₀ hz
    have he := ball_subset_ball (by linarith : r/2 ≤ δ) hz
    refine ⟨?_,(h.hol _ he).continuousAt.tendsto.comp hu.lim⟩
    filter_upwards [hu.hol,hu.lim.eventually (isOpen_ball.eventually_mem he)] with p hp hx
    exact (h.hol _ hx).comp (f := P p.1) hp
  intro a z hz
  obtain ⟨hu,he⟩ := (hi a).lookup_flow h₀ hz
  filter_upwards [he,((phase_flow a z).pair hu).eventually
    (hh a z (ball_subset_ball (by linarith : r/2 ≤ 3*r) hz)).2] with p hp hx
  refine ⟨hp,hx.trans ?_⟩
  exact iff_of_eq (congrArg (fun z => z ∈ E p.1 (B p.1 p.2.1)) hp)

end LeanLibrary.EscapePaths
