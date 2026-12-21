module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopFinish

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


structure PassageLift (F : ℂ → ℂ) (D : Set ℂ)
    (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ) (b : J → ℂ) (C : ℕ → J → ℂ → ℂ)
    (X : ℂ → ℂ) (v : ℂ) (Yₙ : ℕ → ℂ × ℂ → ℂ) (B B₁ : ℕ → ℂ → ℂ)
    (Dₙ : ℕ → ℕ) (δ : ℝ) (c : ℂ) (m₁ : ℤ) (R : ℝ) (Y : ℂ → ℂ) : Prop where
  growing : Tendsto Dₙ atTop atTop
  flight : FlightClock Dₙ B B₁
  shift : ∀ a, Tendsto (uncurry B₁) (nearby a) (𝓝 c)
  band : TraceBand Yₙ (flightSpan B δ) v (returnTest 1 E) E
  entry : EntryLift G Yₙ X m₁ R
  exit : ∀ᶠ i : ℕ in atTop, ∀ x : ℝ, 0 ≤ x →
    let w := loopClock b (-x) - c - i
    (∀ a, Flow (a,w) (atFlight Yₙ B) (Y w)) ∧ Y w ∈ transient F D
  join : ∃ᶠ i : ℕ in atTop, ∃ q W, TerminalJoin D E b C Yₙ B B₁ i q W

theorem PassageLift.construct
    (h : PassageLift F D G E b C X v Yₙ B B₁ Dₙ δ c m₁ R Y)
    (hc : LogMotion E b C) (hb : BoundaryLoop D b)
    (hr : RightInverse F D A X v τ) (a : ℂ) (hr' : 0 < r) (he : 0 < ε) :
    ∀ᶠ j : ℤ in atTop, ∀ m : ℤ,
      ∃ length T q W left right,
        EndPassage D G E (b 0) (projectMotion C) X v (a+m) r ε (j-m) length T q W ∧
        LongTrack (a+m) v length T left right ∧
        (a+m = 0 → ∀ x ≥ 0, left x ∈ transient F D) ∧ (∀ x ≥ 0, right x ∈ transient F D) := by
  obtain ⟨L,_,hh⟩ := h.band.tubes hc h.flight h.growing he
  let M := max L (max (R+1) (τ-m₁+1))
  have hl : L ≤ M := le_max_left ..
  have hi : R < M := lt_of_lt_of_le (lt_add_one R)
    ((le_max_left ..).trans (le_max_right ..))
  have hj : τ-(m₁:ℝ) < M := lt_of_lt_of_le (lt_add_one _)
    ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨i,⟨q,W,hm⟩,ho,hw⟩ :=
    (h.join.and_eventually (h.exit.and (hc.margins h.shift M δ))).exists
  have ht : Tendsto (fun j : ℤ => j-m₁) atTop atTop :=
    tendsto_atTop.2 fun u => (eventually_ge_atTop (u+m₁)).mono fun _ hz =>
      le_sub_iff_add_le.mpr hz
  filter_upwards [ht.eventually (hw a (2*r))] with j hz m
  let J₀ := j-m₁-m
  have hx : Margins C B₁ i J₀ M δ (closedBall (a+m) (2*r)) := hz m
  obtain ⟨hu,hs⟩ := hh _ _ _ _ hr' (hx.grow hl)
  have hp := hm.passage h.flight hc h.shift h.entry hx hi hu hs
  rw [show J₀+m₁ = j-m by dsimp [J₀]; omega] at hp
  have ha := mem_closedBall_self (x := a+(m:ℂ)) (show 0 ≤ 2*r by positivity)
  have hd (x : ℝ) := (hx.limit hc (h.shift _) ha x).1
  have hy (x : ℝ) (hx' : 0 ≤ x) : loopClock b x + (a+m) + J₀ ∈ far R :=
    hi.trans_le ((le_add_of_nonneg_right hx').trans (hd x))
  have ht' := h.band.track (X := fun z => X (z+m₁)) (Y := Y) hc h.flight h.growing hx ha
    (h.shift _) (fun x hx' => (h.entry.read _ (hy x hx') _).1)
    (fun x hx' => (ho x hx').1 _)
  refine ⟨_,_,_,_,_,_,hp,ht',?_,fun x hx' => (ho x hx').2⟩
  intro he' x hx'
  have hg := hd x
  rw [he',add_zero] at hg ⊢
  apply EntryLift.transient hr hb
  change τ < (loopClock b x + ↑J₀ + m₁).re
  rw [add_re,intCast_re]; linarith


def PassageLifts (F : ℂ → ℂ) (D : Set ℂ)
    (G : ℕ → ℂ × ℂ → ℂ) (E : ℕ → ℂ → Set ℂ) (b : J → ℂ) (C : ℕ → J → ℂ → ℂ) :=
  ∀ {A X v τ}, Inverse F D A → RightInverse F D A X v τ → v ∉ D →
    ∃ Yₙ B B₁ Dₙ δ c m₁ R Y, PassageLift F D G E b C X v Yₙ B B₁ Dₙ δ c m₁ R Y

theorem PassageLifts.tracks (h : PassageLifts F D G E b C) (hc : LogMotion E b C)
    (hb : BoundaryLoop D b) : Tracks F D G E (b 0) (projectMotion C) := by
  intro A X v τ i hr hv a r hr' ε he
  obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := h i hr hv
  filter_upwards [hp.construct hc hb hr a hr' he] with j hj m
  obtain ⟨_,_,_,_,_,_,he',hl,_⟩ := hj m
  exact ⟨_,_,_,_,he',fun _ => ⟨_,_,hl⟩⟩

theorem PassageLifts.approach (h : PassageLifts F D G E b C) (hc : LogMotion E b C)
    (hb : BoundaryLoop D b) :
    Approach F D (transient F D) G E (b 0) (projectMotion C) 0 := by
  rw [← Int.cast_zero (R := ℂ)]
  apply approach_of_tracks (transient_back F D)
  intro A X v τ i hr hv
  obtain ⟨_,_,_,_,_,_,_,_,_,hp⟩ := h i hr hv
  filter_upwards [hp.construct hc hb hr 0 one_pos one_pos] with j hj
  have hh := hj 0
  simp only [Int.cast_zero,add_zero,sub_zero] at hh ⊢
  obtain ⟨_,_,_,_,_,_,he,hl,hi,ho⟩ := hh
  exact ⟨_,_,_,_,_,_,_,_,he,hl,hi trivial,ho⟩

end LeanLibrary.EscapePaths
