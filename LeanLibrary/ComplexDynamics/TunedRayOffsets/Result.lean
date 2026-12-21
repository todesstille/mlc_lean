module

public import LeanLibrary.ComplexDynamics.TunedRayOffsets.Offsets

/-! TunedRayOffsets — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TunedRayOffsets

open Function Set Filter Metric Topology Complex
open LeanLibrary.Tuning LeanLibrary.Tuning.Root LeanLibrary.OuterBridge
open LeanLibrary.DynamicalRays LeanLibrary.UnitFractionOrbit LeanLibrary.MarkedWake
open LeanLibrary.PeriodicParameterPair LeanLibrary.PeriodicDirections
variable {P Q : Root} {j b : Bool} {i k l m q : ℕ} {u : ℂ} {s t : ℝ}
open LeanLibrary.ExternalEscape LeanLibrary.CharacteristicGap
open scoped ComplexConjugate
open LeanLibrary.ParameterRays LeanLibrary.MandelbrotUniformization LeanLibrary.BottcherWindow
open LeanLibrary.ExternalPotential LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk LeanLibrary.CriticalCoordinate

open LeanLibrary.TunedRayProximity
open LeanLibrary.ParameterRays LeanLibrary.PeriodicEdges LeanLibrary.ClosedWake
open LeanLibrary.RayPhaseWindow LeanLibrary.HyperbolicComponents
variable {a d b₀ B H : ℝ} {w c : ℂ} {n : ℕ}

open LeanLibrary.SecondAccessCap

theorem vertex_lift (h : P ≠ cusp) (hq : 1 < q) (hp : P.point = plane q 0) :
    ∃ r : ℤ, (frame h).a + r = firstAngle q ∧ (frame h).b + r = 2*firstAngle q := by
  have hw := (frame h).wake
  rw [hp] at hw
  obtain ⟨hl,hr⟩ := ordered_pair_unique hw (TruncatedWake.primary hq)
  have he := (SatelliteNesting.root_portrait hw).2.choose_spec.lower.le
  obtain ⟨r,h⟩ := lifts hw
  refine ⟨r,unit_lift_unique (h _ (left_mem_Icc.mpr he)) (edge_unit hq (mem_insert _ _)) ?_,
    unit_lift_unique (h _ (right_mem_Icc.mpr he))
      (edge_unit hq (mem_insert_of_mem _ (mem_singleton _))) ?_⟩
  · rw [ExteriorSector.direction_periodic,hl]
  rw [ExteriorSector.direction_periodic,hr]

theorem primary (hq : 1 < q) (hp : P.point = plane q 0)
    (hm : 1 < m) (g : Q ≠ cusp)
    (hc : Q.point = plane m 0 ∨ Q.point = conj (plane m 0)) :
    ∃ x ∈ ({firstAngle q,2*firstAngle q} : Set ℝ), ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    ∀ u ∈ parameterAccess (P.tune Q).point,
    ∃ r ∈ ({1,(2:ℝ)^q} : Set ℝ), u = direction (x+σ*r*firstAngle (q*m)) := by
  have he := primary_time hq hp
  have h : P ≠ cusp := Root.nontrivial.mp (by rwa [he])
  obtain ⟨b,hb⟩ := offsets h g hm hc
  obtain ⟨j,h₁,h₂⟩ := vertex_lift h hq hp
  let x := edge (frame h).a (frame h).b b
  let σ : ℝ := if b then -1 else 1
  have hx : x+j ∈ ({firstAngle q,2*firstAngle q} : Set ℝ) := by
    cases b <;> simp [x,edge,h₁,h₂]
  have ha : edge (frame h).a (frame h).b (!b)-x = σ*firstAngle q := by
    cases b <;> simp [edge,x,σ] <;> linarith
  refine ⟨x+j,hx,σ,by unfold σ;split <;> simp,?_⟩
  intro u hu
  obtain ⟨t,_,ht,r,hr,ht'⟩ := hb _ hu
  rw [he] at hr ht'
  have h₀ : (2:ℝ)^q-1 ≠ 0 := sub_ne_zero.mpr
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (by omega : q ≠ 0)).ne'
  have h₃ : (2:ℝ)^(q*m)-1 ≠ 0 := sub_ne_zero.mpr
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (by positivity : q*m ≠ 0)).ne'
  have hg : (t-x)*(2^(q*m)-1) = σ*r := by
    rw [ht',ha,firstAngle]
    field_simp
  have hk : t-x = σ*r*firstAngle (q*m) := by
    rw [firstAngle,← mul_div_assoc,mul_one,eq_div_iff h₃]
    exact hg
  refine ⟨r,hr,?_⟩
  rw [← hk,show x+j+(t-x) = t+j by ring,ExteriorSector.direction_periodic,ht]

end LeanLibrary.TunedRayOffsets
