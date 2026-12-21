module

public import LeanLibrary.ComplexDynamics.OppositeDepths.Zone

/-! OppositeDepths — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.OppositeDepths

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
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal

open LeanLibrary.PathLimits LeanLibrary.PeriodicAnchor LeanLibrary.RepellingAccess
open LeanLibrary.FirstAccess

open LeanLibrary.PhysicalFlightMarks LeanLibrary.CanonicalRayCharts

theorem entry (hK : 0 < K) :
    ∀ᶠ j : ℕ in atTop, ∃ S : Set ℂ, IsCompact S ∧ S ⊆ zone K j j ∧
      ∃ r > (0:ℝ), ∀ᶠ n in atTop, ∀ u ∈ ball (-1:ℂ) r, initial n j u ∈ S := by
  filter_upwards [incoming (show 0 < 8*K by positivity),
    critical_limit.eventually (ball_mem_nhds _ one_pos)] with j hj ht
  have hh : (lavaurs (-1))^[j] 0 ∈ zone K j j := by
    refine ⟨(nonescaping j).2,?_,hj⟩
    rw [mark,(HornAttraction.transit j).2,critical_iterate]
    exact mem_ball_zero_iff.mp ht
  obtain ⟨r,hr,hg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((zone_open _ _ _).mem_nhds hh)
  have he := (LavaursCapture.enter (nonescaping j).1) (closedBall_mem_nhds _ hr)
  obtain ⟨S,hS,T,hT,hst⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨_,isCompact_closedBall _ _,hg,ε,hε,?_⟩
  filter_upwards [hS] with n hn u hu
  have hv : LavaursCapture.late (n,u) j 0 ∈ closedBall _ r := hst (a := (n,u)) ⟨hn,hs hu⟩
  rw [PhysicalFlightMarks.initial,RootPetal.advance,Nat.mul_comm,iterate_mul]
  exact hv

theorem exit (hK : 0 < K) :
    ∀ᶠ j : ℕ in atTop, ∃ S : Set ℂ, IsCompact S ∧ S ⊆ zone K j (-j) ∧
      ∃ r > (0:ℝ), ∀ᶠ n in atTop, ∀ u ∈ ball (-1:ℂ) r,
        PeriodicWindow.segment (j+2) 1 1 1 S n u := by
  filter_upwards [link_zone 0 hK] with j hj
  rw [pow_zero] at hj
  have hh := (PhysicalSeams.in_links (p := 1) one_ne_zero j one_pos 1).trans hj
  obtain ⟨Y,V,hY,_,_,hvy,hv,_,_,N,r,hr,he⟩ :=
    shared_window one_ne_zero (show 2 ≤ j+2 by omega) one_pos (by norm_num) le_rfl
      (row_spec 1 (j+1)) (row_spec 1 (j+2)) (zone_open _ _ _) hh
  refine ⟨Y,hY,hvy.trans (interior_subset.trans (hv.trans inter_subset_left)),r,hr,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn u hu t ht ht'
  obtain ⟨hc,hy⟩ := he _ hn _ hu _ ht ht'
  exact ⟨hc,interior_subset hy⟩

end LeanLibrary.OppositeDepths
