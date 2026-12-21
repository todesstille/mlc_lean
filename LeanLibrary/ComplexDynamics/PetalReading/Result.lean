module

public import LeanLibrary.ComplexDynamics.PetalReading.Uniform

/-! PetalReading — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PetalReading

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

/-- The entry time is chosen solely from the compact set. -/
theorem compact_read {K : Set ℂ} (hk : IsCompact K) (hb : K ⊆ basin) :
    ∀ᶠ m : ℕ in atTop, ∀ {l C δ} {P Q : ℕ → ℂ → ℂ → ℂ},
    0 < δ → (∀ᶠ n in atTop, Data n l C δ (P n) (Q n)) → ∀ ε > (0:ℝ),
    ∃ r > 0, r ≤ δ ∧ ∀ᶠ n in atTop, ∀ u ∈ ball (-1:ℂ) r, ∀ z ∈ K,
      ready n l m C δ (P n) u z ∧
      AnalyticAt ℂ (uncurry (clock n m C δ (P n))) (u,z) ∧
      AnalyticAt ℂ (uncurry (printMark n m C δ (P n))) (u,z) ∧
      dist (clock n m C δ (P n) u z) (coord z) < ε ∧
      dist (printMark n m C δ (P n) u z) (LeanLibrary.MarkedProjection.mark z) < ε := by
  filter_upwards [late hk hb] with m hm l C δ P Q hd hdata ε he
  refine uniformize hd ?_ hdata
  intro d p b
  filter_upwards [hm b ε he,b.data] with i hi h z hz
  obtain ⟨hr,ht⟩ := hi z hz
  exact ⟨hr,h.clock_analytic hr,h.mark_analytic hr,ht⟩

end LeanLibrary.PetalReading
