module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReversePassage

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

variable {B₂ : ℕ → ℂ → ℂ}

variable {B₃ : ℕ → ℂ → ℂ}

variable {kSeq : ℕ → ℕ} {ζ : ℕ → ℂ}


theorem StageLimit.neg_disk (h : StageLimit f₀ g S) (s : Sheet F D) (d : DisksAt F D 1)
    (b : Family F D G) (he : Matches f₀ G) :
    ball (0:ℂ) (27/8) ⊆ flip D ∧ EqOn (mirror F) (normalizeValue (mirror g)) (ball 0 (27/8)) := by
  obtain ⟨hd,hf⟩ := h.disk s d b he
  have hh (z : ℂ) (hz : z ∈ ball (0:ℂ) (27/8)) : conj z ∈ ball (0:ℂ) (27/8) := by simpa using hz
  refine ⟨fun z hz => hd (hh z hz),fun z hz => ?_⟩
  rw [mirror,hf (hh z hz),normalize_mirror_value,starRingEnd_self_apply]

theorem StageLimit.neg_agreement (h : StageLimit f₀ g S) (s : Sheet F D) (d : DisksAt F D 1)
    (b : Family F D G) (he : Matches f₀ G) (hL : 0 ≤ L) (hr : 0 ≤ r) (hr' : r < 27/8) :
    ∀ᶠ n in atTop, EqOn (reverseFamily G n) (f₀ n).reversedAction
      (closedBall (0:ℂ) L ×ˢ closedBall (0:ℂ) r) := by
  filter_upwards [h.agreement s d b he hL hr hr'] with n hn p hp
  have hh := hn (show (angleMirror p.1,conj p.2) ∈ _ from
    ⟨by simpa [angleMirror] using hp.1,by simpa using hp.2⟩)
  have heq : reverseFamily G n p = reverseFamily (fun i => (f₀ i).localAction) n p :=
    congrArg (starRingEnd ℂ) hh
  rwa [reverse_actions] at heq

theorem StageLimit.neg_transit (h : StageLimit f₀ g S) (s : Sheet F D) (d : DisksAt F D 1)
    (b : Family F D G) (he : Matches f₀ G) (ha : turn a = 1)
    (hk : K ⊆ outlet (-e.loss)) (hc : IsCompact K) :
    ∀ᶠ p : ℕ × ℕ in atTop, ∀ z ∈ K, ∀ i ≤ p.2,
      let t := tune a p.2 z
      moved (reverseFamily G) i p.1 t = moved (fun j => (f₀ j).reversedAction) i p.1 t ∧
        moved (reverseFamily G) i p.1 t ∈ closedBall (0:ℂ) (27/20) ∧ moved (reverseFamily G) i p.1 t ≠ 0 := by
  obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
  have hh := reverse_transit_disk h.large ha hk hc.isBounded
  rw [← prod_atTop_atTop_eq] at hh ⊢
  filter_upwards [hh,tendsto_fst.eventually (h.neg_agreement s d b he
    (by positivity : 0 ≤ ‖a‖+1) (by norm_num : (0:ℝ) ≤ 27/20) (by norm_num)),
    tendsto_snd.eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (B+1)))] with p hp hn hq z hz i hi
  intro t
  have ht := mem_closedBall_zero_iff.mpr (tune_large (a := a) hq (hB _ hz)).2.2
  have hu : moved (reverseFamily G) i p.1 t = moved (fun j => (f₀ j).reversedAction) i p.1 t := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hl := Nat.le_of_succ_le hi
      simp only [moved,ih hl]
      exact hn (show (t,moved (fun j => (f₀ j).reversedAction) i p.1 t) ∈ _ from
        ⟨ht,(hp z hz i hl).1⟩)
  exact ⟨hu,hu.symm ▸ hp z hz i hi⟩

theorem StageLimit.neg_passages (h : StageLimit f₀ g S) (s : Sheet F D) (d : DisksAt F D 1)
    (b : Family F D G) (he : Matches f₀ G) (ha : turn a = 1) (e : Calibration) :
    ∃ U, PassageLimit a U (outlet (-e.loss)) (reverseFamily G) ∧
      OutSector (mirror F) U (outlet (-e.loss)) (normalizedCoeff (mirror g)) ∧
      InTransit a (outlet (-e.loss)) (flip D) (reverseFamily G) := by
  obtain ⟨Z,hZ⟩ := RegularOrbit.reference_exists (mirror_based h.based).base
  obtain ⟨y,hy⟩ := canonical_exists e (mirror_based h.based) hZ
  obtain ⟨_,_,ht⟩ := hy.trace
  obtain ⟨hd,hf⟩ := h.neg_disk s d b he
  have hs := trace_out (mirror_based h.based) hy.repeller ht
    (hf.mono (closedBall_subset_ball (by norm_num : (27:ℝ)/10 < 27/8)))
  rw [show 1-e.loss-1 = -e.loss by ring] at hs
  have hw := reverse_transit_passage h hZ hy ha
  refine ⟨_,⟨hw.op,hw.hol,hw.inj,?_,?_⟩,hs,?_⟩
  · intro K hk hc
    obtain ⟨L,hl,hi,hL⟩ := exists_compact_between hc hw.op hk
    filter_upwards [hw.analytic K hk hc,h.neg_transit s d b he ha hL hl] with p hp hu z hz
    refine (hp z hz).congr ?_
    filter_upwards [eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp (hi hz))]
      with w hw using (hu w hw _ le_rfl).1.symm
  · intro K hk hc
    apply (hw.limit K hk hc).congr
    filter_upwards [h.neg_transit s d b he ha hk hc] with p hp z hz using (hp z hz _ le_rfl).1.symm
  intro K hk hc
  refine ⟨_,(closedBall_subset_ball (by norm_num : (27:ℝ)/20 < 27/8)).trans hd,
    isCompact_closedBall _ _,?_⟩
  filter_upwards [h.neg_transit s d b he ha hk hc] with p hp z hz i hi using (hp z hz i hi.le).2

end LeanLibrary.EscapePaths
