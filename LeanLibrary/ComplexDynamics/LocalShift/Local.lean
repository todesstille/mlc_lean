module

public import LeanLibrary.ComplexDynamics.LocalShift.Shifts

/-! LocalShift — Local. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel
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

variable {j' k' : ℤ} {p q r' : ℕ}

def stay (h : ℂ → ℂ) (a : ℂ) (m : ℕ) :=
  {z | ∀ i ≤ m, (twist h (turn a))^[i] z ∈ localDisk}

theorem maps (hi : Input h a) (hx : x ∈ localDisk) :
    turn a*x ∈ ball (0:ℂ) (1/2) :=
  ball_subset_ball (by norm_num [QuantitativeInverse.radius])
    (FixedPointFactor.scaled_local hi.window_mem hx)

theorem local_analytic (hi : Input h a) (hx : x ∈ localDisk) :
    AnalyticAt ℂ (twist h (turn a)) x :=
  ((base_data hi.base).analytic _ (maps hi hx)).comp
    (f := fun z => turn a*z) (analyticAt_const.fun_mul analyticAt_id)

theorem regular (hi : Input h a) (hx : x ∈ stay h a m) :
    AnalyticAt ℂ ((twist h (turn a))^[m]) x := by
  induction m with
  | zero => exact analyticAt_id
  | succ m ih =>
    rw [iterate_succ']
    exact (local_analytic hi (hx m (by omega))).comp (ih (fun i h => hx i (by omega)))

theorem neighborhood (hi : Input h a) (hx : x ∈ stay h a m) :
    stay h a m ∈ 𝓝 x := by
  have hh : ∀ᶠ t in 𝓝 x, ∀ i ∈ Finset.range (m+1),
      (twist h (turn a))^[i] t ∈ localDisk := by
    refine (eventually_all_finite (Finset.range (m+1)).finite_toSet).mpr ?_
    intro i hi'
    have hu : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi')
    have hz : x ∈ stay h a i := fun j hj => hx j (le_trans hj hu)
    exact (regular hi hz).continuousAt (isOpen_ball.mem_nhds (hx i hu))
  filter_upwards [hh] with t ht i h
  exact ht i (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem reverse (hi : Input h a) (b : Trip h a m x y) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G y ∧ ∀ᶠ z in 𝓝 y, Trip h a m (G z) z := by
  let F := (twist h (turn a))^[m]
  let S := stay h a m
  have hx : x ∈ S := b.stays
  have ha := regular hi hx
  have hn := neighborhood hi hx
  have hc : InjOn F S := fun u hu v hv e =>
    (show Trip h a m u (F v) from ⟨e,hu⟩).unique ⟨rfl,hv⟩ hi
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp ⟨S,hn,hc⟩
  rw [← b.last]
  refine ⟨invFunOn F S,?_,?_⟩
  · apply (analyticAt_comp_iff_of_deriv_ne_zero ha hd).mp
    apply analyticAt_id.congr
    filter_upwards [hn] with t ht using (hc.leftInvOn_invFunOn ht).symm
  rw [← ha.hasStrictDerivAt.map_nhds_eq hd,eventually_map]
  filter_upwards [hn] with t ht
  change Trip h a m (invFunOn F S (F t)) (F t)
  rw [hc.leftInvOn_invFunOn ht]
  exact ⟨rfl,ht⟩

end LeanLibrary.LocalShift
