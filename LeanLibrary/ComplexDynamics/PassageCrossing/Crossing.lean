module

public import LeanLibrary.ComplexDynamics.PassageCrossing.Rays

/-! PassageCrossing — Crossing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PassageCrossing
open LeanLibrary.ExteriorCylinder LeanLibrary.SignedFamily LeanLibrary.PetalSaturation
open LeanLibrary.ReflectedChild LeanLibrary.CriticalChartBox LeanLibrary.ReflectedLift
open LeanLibrary.SectorReflection LeanLibrary.SignedOrbit
open LeanLibrary.CalibratedPanel LeanLibrary.CommonPetal LeanLibrary.FamilyReturn
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

variable {d : Profile} {C δ μ : ℝ} {L : (ℂ → ℂ) → ℂ → ℂ} {O T : Operator} {i : ℂ}

def cutRegion : Set ℂ := {x | x.im = 0 → 0 < x.re ∧ x.re < 1}

theorem scaled_ray (b : Passage h a D R ρ W) (hz : z ∈ AbelSeam.strip)
    (hn : (n:ℝ)+reserve R D ≤ a⁻¹.re) :
    a * path h a W z n ∈ cutRegion := by
  obtain ⟨c,_,_,hp⟩ := b.chain hz hn
  have hr := b.range
  have hm := b.control
  have hu : (n:ℝ) ≤ a⁻¹.re := by linarith [reserve_pos R D]
  have hc := rough hm c
  intro hi
  let v := path h a W z n
  have he : v = ((a*v).re:ℂ)*a⁻¹ := by
    have hh : ((a*v).re:ℂ) = a*v := Complex.ext rfl (by rw [ofReal_im]; exact hi.symm)
    rw [hh,mul_comm a,mul_assoc,mul_inv_cancel₀ hr.sector.1,mul_one]
  refine ⟨ray_position hr hc he,?_⟩
  by_contra! hge
  obtain ⟨hd,hs,hx⟩ := late_ray hr hc hu he hge
  have hv : 1 ≤ ‖v-a⁻¹‖ := by change 2*D ≤ ‖v-a⁻¹‖ at hp; linarith [hr.large]
  have hu' := late_cost (coefficient_bound hm.input) hv hd
  have ht := hm.absolute_time c hu hs
  have hl := (abs_le.mp ((abs_re_le_norm _).trans hu')).1
  have hh := (abs_le.mp ((abs_re_le_norm _).trans ht)).2
  simp only [sub_re,add_re,natCast_re] at hl hh
  have hb : 4*D + surcharge + totalBound + startBound R + 3 ≤ reserve R D := le_max_right _ _
  have hs' := hr.size
  unfold precision at hs'
  unfold v at *
  linarith [(abs_le.mp (re_strip c.mem)).2]

theorem passage_cut (p : Passage h a D R ρ W)
    (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re) (hz : z ∈ wide N) :
    a * extended h a W N z ∈ cutRegion :=
  scaled_ray p (slice_strip (index_in hz)) (limit_index hn (index_le N z))

end LeanLibrary.PassageCrossing
