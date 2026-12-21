module

public import LeanLibrary.ComplexDynamics.PhaseWindow.Branch

/-! PhaseWindow — Prepare. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseWindow

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

def aim (n : ℕ) (p : ℂ × ℂ) := reciprocal Qzero (chain n p ^ 2)

theorem aim_analytic (n : ℕ) (hu : u ∈ X) :
    AnalyticAt ℂ (aim n) (u,0) := by
  have h : chain n (u,0) ∈ X := by rw [initial_chain];exact stepQ_maps.iterate _ hu
  exact ((analyticAt_const.fun_mul ((analytic_chain hu n).fun_pow 2)).fun_inv
    (mul_ne_zero (coeff_ne (show Qzero ∈ baseClass from Or.inl rfl)) (pow_ne_zero 2 h.1))).neg

theorem on_tube {P : ℂ × ℂ → Prop} (hk : IsCompact K)
    (hp : ∀ u ∈ K, ∀ᶠ p in 𝓝 (u, (0:ℂ)), P p) :
    ∃ r > 0, ∀ u ∈ K, ∀ a ∈ ball (0:ℂ) r, P (u,a) := by
  have h : K ×ˢ {(0:ℂ)} ⊆ interior {p | P p} := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    rw [show v = 0 from hv]
    exact mem_interior_iff_mem_nhds.mpr (hp u hu)
  obtain ⟨A,B,_,hb,ha,h₀,hm⟩ := generalized_tube_lemma hk isCompact_singleton isOpen_interior h
  obtain ⟨r,hr,hb'⟩ := Metric.isOpen_iff.mp hb _ (h₀ (mem_singleton _))
  exact ⟨r,hr,fun _ hu _ hv => interior_subset (hm (show (_,_) ∈ A ×ˢ B from
    ⟨ha hu,hb' hv⟩))⟩

structure Ready (K : Set ℂ) (n : ℕ) (r : ℝ) : Prop where
  positive : 0 < n
  radius : 0 < r
  valid : ∀ u ∈ K, ∀ a ∈ ball (0:ℂ) r, Stays n (u,a) ∧
    AnalyticAt ℂ (aim n) (u,a) ∧ dist (aim n (u,a)) (-(n:ℂ)) < (n:ℝ)/32

theorem prepare (hk : IsCompact K) (hi : K ⊆ X) :
    ∀ᶠ n : ℕ in atTop, ∃ r, Ready K n r := by
  filter_upwards [late hk hi (show (0:ℝ) < 1/32 by norm_num),
    eventually_gt_atTop 0] with n hn hn'
  suffices hh : ∀ u ∈ K, ∀ᶠ p in 𝓝 (u,(0:ℂ)),
      Stays n p ∧ AnalyticAt ℂ (aim n) p ∧ dist (aim n p) (-(n:ℂ)) < (n:ℝ)/32 by
    obtain ⟨r,hr,h⟩ := on_tube hk hh
    exact ⟨r,hn',hr,h⟩
  intro u hu
  have he : dist (aim n (u,0)) (-(n:ℂ)) < (n:ℝ)/32 := by
    change dist (-(RepellingFatou.time Qzero (chain n (u,0)))) (-(n:ℂ)) < _
    rw [dist_neg_neg,dist_eq_norm,initial_chain]
    simpa only [one_div,div_eq_mul_inv,one_mul] using hn quad_branch u hu
  have ha := aim_analytic n (hi hu)
  exact (stays_near (hi hu) n).and (ha.eventually_analyticAt.and
    (ha.continuousAt.eventually (isOpen_ball.eventually_mem he)))

end LeanLibrary.PhaseWindow
