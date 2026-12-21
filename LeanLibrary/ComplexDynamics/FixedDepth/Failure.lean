module

public import LeanLibrary.ComplexDynamics.FixedDepth.Family

/-! FixedDepth — Failure. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FixedDepth

open LeanLibrary.TraceBarrier LeanLibrary.BlockWindow LeanLibrary.BoundedTransfer LeanLibrary.TowerBarrier LeanLibrary.LimbSheets LeanLibrary.SatelliteNesting LeanLibrary.ChildInWake

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.HighTypeLimb LeanLibrary.LimbTransfer LeanLibrary.RotationSheets LeanLibrary.RotationTree LeanLibrary.BlockFraction LeanLibrary.ReturnRecognition LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.RationalAttachments LeanLibrary.RationalSatelliteChains
open LeanLibrary.CardioidPortrait LeanLibrary.SatelliteTower
open LeanLibrary.ClosedWake LeanLibrary.MarkedWake LeanLibrary.WakeBoundary
open LeanLibrary.SatelliteSector
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {V D : Set ℂ} {mH : ℕ → Set ℂ} {roots : ℕ → ℂ} {ang : ℕ → ℚ}
variable {ξ η : ℝ} {k : ℕ} {L : List ℤ} {θ : ℚ}
variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g : ℂ → ℂ} {s z a v b : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}


variable {W : List ℤ} {d : ℕ → ℤ} {w : ℕ → List ℤ} {M : ℕ} {φ : ℕ → ℕ}

variable {s : ℕ → Sample n M}

theorem extract_failure (hu : ¬ Uniform n M) :
    ∃ s : ℕ → Sample n M, Family s ∧ ¬ Tame s := by
  have hh (t : ℕ) : ∃ x : Sample n M, x.small (1/((t:ℝ)+1)) ∧
      ¬ (((t:ℝ)+2)⁻¹ < x.mass ∧ x.mass < (t:ℝ)+2) := by
    by_contra! h
    exact hu ⟨_,by positivity,_,by linarith [(Nat.cast_nonneg (α := ℝ) t)],h⟩
  choose x hsmall hbad using hh
  obtain ⟨φ,hφ,h⟩ := extract_all (n := n+1) (s := fun t => (x t).word)
    (fun t i hi => (x t).length i (Nat.le_of_lt_succ hi))
  have hd : Tendsto (fun t => (φ t:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  refine ⟨x ∘ φ,⟨fun i hi => h i (by omega),?_⟩,?_⟩
  · intro i hi hp
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hl := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with t ht
    rw [dist_zero_right]
    exact (hsmall (φ t) i hi hp).trans ht
  rintro ⟨a,b,ha,hf⟩
  obtain ⟨t,⟨hl,hu'⟩,ht,hb⟩ := (hf.and_eventually ((hd.eventually (eventually_ge_atTop a⁻¹)).and
    (hd.eventually (eventually_ge_atTop b)))).exists
  apply hbad (φ t)
  exact ⟨lt_of_lt_of_le ((inv_lt_comm₀ (by positivity) ha).mpr (by linarith)) hl,
    hu'.trans_lt (by linarith)⟩

/-- It suffices to obtain the two bounds on infinitely many members
of each regular family with all but the first angles tending to zero.
No constant needs to be specified uniformly over the families. -/
theorem by_families
    (h : ∀ s : ℕ → Sample n M, Family s →
      ∀ (L : ℕ → List ℤ) (d : ℕ → ℤ) (W : List ℤ),
      Regular L → Escapes d → Valid W → (∀ t, Valid (L t)) →
      (∀ t, (s t).word n = L t ++ d t::W) → Tame s) : Uniform n M := by
  by_contra hn
  obtain ⟨s,hs,hh⟩ := extract_failure hn
  obtain ⟨L,d,W,hL,hd,hw,hv,he⟩ := hs.final_split hh
  exact hh (h s hs L d W hL hd hw hv he)

end LeanLibrary.FixedDepth
