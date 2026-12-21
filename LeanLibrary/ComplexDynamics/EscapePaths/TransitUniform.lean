module

public import LeanLibrary.ComplexDynamics.EscapePaths.TransitSequence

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

theorem transit_uniform (h : StageLimit f₀ F S) (hu : RegularOrbit.Reference F U)
    (b : Canonical e F U g) (ha : turn a = 1)
    (hk : K ⊆ outlet (-e.loss)) (hc : IsCompact K) :
    TendstoUniformlyOn (fun p : ℕ × ℕ =>
      passage (fun j => (f₀ j).localAction) a p.1 p.2) (outValue g) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  by_contra hn
  have bad (n : ℕ) : ∃ i ≥ n, ∃ k ≥ n, ∃ z ∈ K,
      ε ≤ dist (outValue g z) (passage (fun j => (f₀ j).localAction) a i k z) := by
    by_contra! hh
    exact hn (eventually_atTop.2 ⟨(n,n),fun p hp => hh p.1 hp.1 p.2 hp.2⟩)
  choose i hi k ht Z hZ hb using bad
  obtain ⟨z,hz,φ,hφ,hx⟩ := hc.tendsto_subseq hZ
  have hg := (tendsto_atTop_mono hi tendsto_id).comp hφ.tendsto_atTop
  have hy := (tendsto_atTop_mono ht tendsto_id).comp hφ.tendsto_atTop
  have hl := transit_seq (h.along hg) hu b ha (hk hz) hy hx
  have hr := out_chart b.repeller
  rw [show 1-e.loss-1 = -e.loss by ring] at hr
  have hn := ((hr.regular _ (hk hz)).continuousAt.tendsto.comp hx).dist hl
  rw [dist_self] at hn
  obtain ⟨n,hn⟩ := (hn.eventually (gt_mem_nhds he)).exists
  apply not_lt.mpr (hb (φ n))
  simpa only [passage,Stage.iterate,comp_apply] using hn

theorem transit_passage (h : StageLimit f₀ F S) (hu : RegularOrbit.Reference F U)
    (b : Canonical e F U g) (ha : turn a = 1) :
    PassageLimit a (outValue g) (outlet (-e.loss)) (fun n => (f₀ n).localAction) := by
  have hr := out_chart b.repeller
  rw [show 1-e.loss-1 = -e.loss by ring] at hr
  exact ⟨outlet_open _,hr.regular,hr.injective,
    fun _ hk hc => local_passage_hol h.large ha hk hc.isBounded,
    fun _ hk hc => transit_uniform h hu b ha hk hc⟩

theorem StageLimit.local_ordinary (h : StageLimit f₀ F S) (ha : turn a = 1) :
    Ordinary (normalizeValue F) (ball 0 (27/8)) (normalizedCoeff F)
      (fun n => (f₀ n).localAction) (fun n => (f₀ n).escapingSet) a := by
  obtain ⟨e⟩ := calibration_exists
  obtain ⟨U,hu⟩ := RegularOrbit.reference_exists h.based.base
  obtain ⟨g,b⟩ := canonical_exists e h.based hu
  obtain ⟨_,_,ht⟩ := b.trace
  have hs := trace_out h.based b.repeller ht (b₀ := normalizeValue F) (fun _ _ => rfl)
  rw [show 1-e.loss-1 = -e.loss by ring] at hs
  exact ⟨_,_,transit_passage h hu b ha,hs,local_transit e h.large ha,
    (Stage.local_full h.large).deep a⟩

end LeanLibrary.EscapePaths
