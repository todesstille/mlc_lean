module

public import LeanLibrary.ComplexDynamics.OppositeDepths.Arcs

/-! OppositeDepths — Zone. -/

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

open LeanLibrary.CanonicalRayCharts LeanLibrary.PhysicalSeams

def zone (K D : ℝ) (s : ℂ) :=
  {z | z ∈ basin ∧ ‖mark z‖ < 1 ∧ 8*K * ‖time (mark z)-s‖ < D}

theorem continuous_at (hz : z ∈ basin) : ContinuousAt (fun z => time (mark z)) z :=
  (transit_analytic HornReciprocal.unit (show mark z ≠ 0 from turns_nz _)).continuousAt.comp
    (analytic_mark z hz).continuousAt

theorem zone_open (K D : ℝ) (s : ℂ) : IsOpen (zone K D s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hb,h₁,h₂⟩
  have hh := (continuous_at hb).sub (continuousAt_const (y := s))
  have hg := (continuousAt_const (y := 8*K)).mul hh.norm
  exact inter_mem (CuspInterior.basin_open.mem_nhds hb)
    (inter_mem ((analytic_mark _ hb).continuousAt.norm.eventually (gt_mem_nhds h₁))
       (hg.eventually (gt_mem_nhds h₂)))

theorem link_zone (m : ℕ) (hK : 0 < K) :
    ∀ᶠ n in atTop, range (link (2^m) n) ∪ range (link (2^m) (n+1)) ⊆
      zone K n (-n) := by
  have hp : (2:ℤ)^m ≠ 0 := pow_ne_zero m two_ne_zero
  have hg := outgoing m (show 0 < 16*K by positivity)
  have he := late_arcs m (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) one_pos))
  filter_upwards [hg,he,(tendsto_add_atTop_nat 1).eventually hg,
    (tendsto_add_atTop_nat 1).eventually he,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (16*K+1))]
    with n hn hv hn' hv' hl
  rintro z (⟨v,rfl⟩|⟨v,rfl⟩)
  · refine ⟨link_interior hp _ _,mem_ball_zero_iff.mp (hv v),?_⟩
    rw [sub_neg_eq_add]
    change 8*K * ‖time (imageLink (2^m) n v)+n‖ < n
    linarith [hn v]
  refine ⟨link_interior hp _ _,mem_ball_zero_iff.mp (hv' v),?_⟩
  rw [sub_neg_eq_add]
  let w := time (imageLink (2^m) (n+1) v)
  change 8*K * ‖w+n‖ < n
  have ht : 16*K * ‖w+((n+1:ℕ):ℂ)‖ < ((n+1:ℕ):ℝ) := hn' v
  have hh := norm_le_norm_sub_add (w+n) (-1)
  rw [norm_neg,norm_one,sub_neg_eq_add,add_assoc] at hh
  push_cast at ht
  linarith [mul_le_mul_of_nonneg_left hh hK.le]

end LeanLibrary.OppositeDepths
