module

public import LeanLibrary.ComplexDynamics.LiftedFamily.Result
public import LeanLibrary.ComplexDynamics.SatelliteTangency.Result

/-! Attracting return multipliers near a simple multiplier root. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReturnRecognition

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.LiftedFamily LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.DigitReturn LeanLibrary.PetalProjection LeanLibrary.PeriodicLift
open LeanLibrary.HyperbolicComponents LeanLibrary.CardioidPortrait
open LeanLibrary.DigitChart LeanLibrary.RotationInverse LeanLibrary.DigitTime
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalInverse LeanLibrary.SheetVertex LeanLibrary.SectorReflection
open LeanLibrary.NormalizedTransit LeanLibrary.PetalExtension LeanLibrary.LocatedReturn
open LeanLibrary.SignedOrbit LeanLibrary.FamilyReturn LeanLibrary.SignedFamily
open LeanLibrary.LiftSeam LeanLibrary.SignedOrbit
open scoped ComplexConjugate

variable {p q : ℕ} {a₀ : ℂ} {J H B : ℂ → ℂ}
variable {c x y u w : ℂ} {f T P α : ℂ → ℂ}
variable {F G Φ : ℂ → ℂ → ℂ} {A g b : ℂ → ℂ} {s z a v : ℂ}
variable {r δ μ C K : ℝ} {S : Set ℂ} {Ω : ℂ → Set ℂ} {m : ℤ} {l n : ℕ}

theorem power (hc : c ∈ locus p) (ho : Occurs c w) (hw : ‖w‖ < 1) :
    ∃ k : ℕ, 0 < k ∧ w = (mu p c)^k := by
  obtain ⟨y,hy⟩ := hc
  obtain ⟨x,n,hn,hfix,rfl⟩ := ho
  have hx := attracts_minimal hn hfix hw
  have hp := same_period hy hx
    (eq_iterate_of_isAttractingPeriodicPt_quadraticMap (paper_attracting hy) (paper_attracting hx))
  subst p
  have hdiv := (show IsPeriodicPt (quadraticMap c) n x from hfix).minimalPeriod_dvd
  refine ⟨_,Nat.div_pos (Nat.le_of_dvd hn hdiv) hx.pos,?_⟩
  rw [mu_eq hx]
  exact (period_power hx.pos hdiv iterate_minimalPeriod).2

theorem single (e : Extends p a H) (hu : u ∈ disk) (ho : Occurs (H u) w)
    (hw : ‖w‖ < 1) (hl : ‖u‖^2 < ‖w‖) : w = u := by
  obtain ⟨k,hk,he⟩ := power (e.inside.locus_subset (e.inside.backward hu)) ho hw
  rw [e.inside.right hu] at he
  rcases (show k = 1 ∨ 1 < k by omega) with h|h
  · simpa [h] using he
  rw [he,norm_pow] at hl
  exact False.elim (hl.not_ge (pow_le_pow_of_le_one (norm_nonneg _)
    (mem_ball_zero_iff.mp hu).le h))

theorem radial {t : ℝ} (ht : 1/2 < t) (ht' : t < 1)
    (hw : ‖w-(t:ℂ)‖ ≤ (1-t)/4) :
    (t:ℂ) ∈ disk ∧ ‖w‖ < 1 ∧ ‖(t:ℂ)‖^2 < ‖w‖ := by
  have he : ‖(t:ℂ)‖ = t := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have hu := norm_sub_norm_le w (t:ℂ)
  have hl := norm_sub_norm_le (t:ℂ) w
  rw [norm_sub_rev (t:ℂ) w] at hl
  refine ⟨mem_ball_zero_iff.mpr (he.trans_lt ht'),by linarith,?_⟩
  rw [he]
  nlinarith

end LeanLibrary.ReturnRecognition
