module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReverseSequence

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

theorem reverse_orbit_hol (hf : (f₀ n).Room) (ht : t ∈ ball (0:ℂ) (f₀ n).width)
    (hx : ∀ i < k, moved (fun j => (f₀ j).reversedAction) i n t ∈ closedBall (0:ℂ) (27/20)) :
    AnalyticAt ℂ (moved (fun j => (f₀ j).reversedAction) k n) t := by
  induction k with
  | zero => exact turn_jet.1 _ (mem_univ _)
  | succ k ih =>
    have hy := closedBall_subset_ball (by norm_num : (27:ℝ)/20 < 27/8) (hx k (by omega))
    let z := moved (fun j => (f₀ j).reversedAction) k n t
    have hh := hf.local_analytic (angleMirror t,conj z) ⟨by simpa [angleMirror] using ht,
      by simpa [z] using hy⟩
    have hz : AnalyticAt ℂ (f₀ n).reversedAction (t,z) := by
      have he := flow_analytic_flip (G := fun n => (f₀ n).localAction) (n := n)
        (a := t) (z := z) hh
      rw [reverse_actions] at he
      exact he
    exact hz.comp (f := fun z => (z,moved (fun j => (f₀ j).reversedAction) k n z))
      (analyticAt_id.prod (ih fun i hi => hx i (by omega)))

theorem reverse_passage_hol (hf : Divergent (fun n => (f₀ n).toFrame)) (ha : turn a = 1)
    (hk : K ⊆ outlet (-e.loss)) (hc : Bornology.IsBounded K) :
    ∀ᶠ p : ℕ × ℕ in atTop, AnalyticOnNhd ℂ (passage (fun n => (f₀ n).reversedAction) a p.1 p.2) K := by
  obtain ⟨B,hB⟩ := hc.exists_norm_le
  have hd := reverse_transit_disk hf ha hk hc
  rw [← prod_atTop_atTop_eq] at hd ⊢
  filter_upwards [hd,tendsto_fst.eventually (Stage.room hf),
    tendsto_fst.eventually ((Stage.growing hf).eventually (eventually_gt_atTop (‖a‖+1))),
    tendsto_snd.eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (B+1)))] with p hp hn hw hq z hz
  have hu := mem_ball_zero_iff.mpr ((tune_large (a := a) hq (hB _ hz)).2.2.trans_lt hw)
  exact (reverse_orbit_hol hn hu (k := p.2) (fun i hi => (hp z hz i hi.le).1)).comp
    (f := tune a p.2) (tune_analytic hq (hB _ hz))

theorem reverse_transit_uniform (h : StageLimit f₀ F S) (hu : RegularOrbit.Reference (mirror F) U)
    (b : Canonical e (mirror F) U g) (ha : turn a = 1)
    (hk : K ⊆ outlet (-e.loss)) (hc : IsCompact K) :
    TendstoUniformlyOn (fun p : ℕ × ℕ =>
      passage (fun j => (f₀ j).reversedAction) a p.1 p.2) (outValue g) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  by_contra hn
  have bad (n : ℕ) : ∃ i ≥ n, ∃ k ≥ n, ∃ z ∈ K,
      ε ≤ dist (outValue g z) (passage (fun j => (f₀ j).reversedAction) a i k z) := by
    by_contra! hh
    exact hn (eventually_atTop.2 ⟨(n,n),fun p hp => hh p.1 hp.1 p.2 hp.2⟩)
  choose i hi k ht Z hZ hb using bad
  obtain ⟨z,hz,φ,hφ,hx⟩ := hc.tendsto_subseq hZ
  have hg := (tendsto_atTop_mono hi tendsto_id).comp hφ.tendsto_atTop
  have hy := (tendsto_atTop_mono ht tendsto_id).comp hφ.tendsto_atTop
  have hl := reverse_transit_seq (h.along hg) hu b ha (hk hz) hy hx
  have hr := out_chart b.repeller
  rw [show 1-e.loss-1 = -e.loss by ring] at hr
  have hn := ((hr.regular _ (hk hz)).continuousAt.tendsto.comp hx).dist hl
  rw [dist_self] at hn
  obtain ⟨n,hn⟩ := (hn.eventually (gt_mem_nhds he)).exists
  apply not_lt.mpr (hb (φ n))
  simpa only [passage,Stage.reversed_iterate,comp_apply] using hn

theorem reverse_transit_passage (h : StageLimit f₀ F S) (hu : RegularOrbit.Reference (mirror F) U)
    (b : Canonical e (mirror F) U g) (ha : turn a = 1) :
    PassageLimit a (outValue g) (outlet (-e.loss)) (fun n => (f₀ n).reversedAction) := by
  have hr := out_chart b.repeller
  rw [show 1-e.loss-1 = -e.loss by ring] at hr
  exact ⟨outlet_open _,hr.regular,hr.injective,
    fun _ hk hc => reverse_passage_hol h.large ha hk hc.isBounded,
    fun _ hk hc => reverse_transit_uniform h hu b ha hk hc⟩

end LeanLibrary.EscapePaths
