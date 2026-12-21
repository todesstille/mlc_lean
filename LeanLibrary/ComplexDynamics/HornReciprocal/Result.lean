module

public import LeanLibrary.ComplexDynamics.HornReciprocal.Convergence

/-! HornReciprocal — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HornReciprocal

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℝ} {a : ℕ → ℂ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

theorem compare {S : Set ℂ} (hs : IsCompact S) (hb : S ⊆ basin) (he : 0 < ε) :
    ∃ r > 0, ∀ z ∈ S, ∀ b y : ℂ, dist b limitCoeff < r → dist y (mark z) < r →
      dist (invertAt b y) (time (mark z)) < ε := by
  let f (p : ℂ × ℂ) := invertAt p.1 p.2
  let g (z : ℂ) := (limitCoeff,mark z)
  have hc : IsCompact (g '' S) :=
    hs.image_of_continuousOn (continuousOn_const.prodMk (analytic_mark.continuousOn.mono hb))
  have hf : ∀ p ∈ g '' S, ContinuousAt f p := by
    rintro _ ⟨z,hz,rfl⟩
    exact ((continuousAt_fst.mul continuousAt_snd).inv₀ (mul_ne_zero unit (turns_nz _))).neg
  obtain ⟨r,hr,hu⟩ := Metric.uniformity_basis_dist.mem_iff.mp
    (hc.uniformContinuousAt_of_continuousAt f hf (Metric.dist_mem_uniformity he))
  refine ⟨r,hr,?_⟩
  intro z hz b y h₁ h₂
  have hh : dist (g z) (b,y) < r := by
    rw [dist_comm,Prod.dist_eq];exact max_lt h₁ h₂
  rw [dist_comm]
  exact hu (a := (g z,(b,y))) hh (mem_image_of_mem g hz)

/-- Both clocks and the reciprocal reading converge uniformly over
a fixed compact subset of the entire incoming basin. -/
theorem compact {S : Set ℂ} (hs : IsCompact S) (hb : S ⊆ basin) :
    ∀ᶠ m : ℕ in atTop, ∀ {l C δ} {P Q : ℕ → ℂ → ℂ → ℂ},
    0 < C → 0 < δ → (∀ᶠ n in atTop, Data n l C δ (P n) (Q n)) → ∀ ε > (0:ℝ),
    ∃ r > 0, r ≤ δ ∧ ∀ᶠ n in atTop, ∀ u ∈ ball (-1:ℂ) r, ∀ z ∈ S,
      ready n l m C δ (P n) u z ∧
      dist (clock n m C δ (P n) u z) (coord z) < ε ∧
      dist (printMark n m C δ (P n) u z) (mark z) < ε ∧
      dist (readout (Q n) u (printMark n m C δ (P n) u z)) (time (mark z)) < ε := by
  filter_upwards [compact_read hs hb] with m hm l C δ P Q hC hδ hd ε he
  obtain ⟨r,hr,hu⟩ := compare hs hb he
  obtain ⟨s,h₁,h₂,h₃⟩ := hm hδ hd (min ε r) (lt_min he hr)
  obtain ⟨s',h₄,_,h₅⟩ := uniform_scale hC hδ hd hr
  refine ⟨min s s',lt_min h₁ h₄,(min_le_left _ _).trans h₂,?_⟩
  filter_upwards [h₃,h₅] with n hn hn' u hu' z hz
  obtain ⟨h,_,_,ha,hb'⟩ := hn _ (ball_subset_ball (min_le_left _ _) hu') _ hz
  refine ⟨h,lt_of_lt_of_le ha (min_le_left _ _),lt_of_lt_of_le hb' (min_le_left _ _),?_⟩
  rw [readout_eq]
  exact hu z hz _ _ (hn' _ (ball_subset_ball (min_le_right _ _) hu'))
    (lt_of_lt_of_le hb' (min_le_right _ _))

end LeanLibrary.HornReciprocal
