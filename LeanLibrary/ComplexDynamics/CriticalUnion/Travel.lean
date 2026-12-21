module

public import LeanLibrary.ComplexDynamics.CriticalUnion.Motion

/-! CriticalUnion — Travel. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalUnion
open LeanLibrary.ConicalChart
open LeanLibrary.LocalShift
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

def Defined (f : ℂ → ℂ) (V : Set ℂ) (n : ℕ) (x : ℂ) :=
  Travel f V n x (f^[n] x)

theorem initial_part (p : Travel f V n x y) (hu : m ≤ n) : Defined f V m x :=
  ⟨rfl,fun _ hj => p.path _ (hj.trans hu)⟩

theorem remove_start (p : Travel f V n x y) (hp : Travel f V r' x z) (hu : r'+m ≤ n) :
    Defined f V m z := by
  refine ⟨rfl,fun i hi => ?_⟩
  rw [← hp.endpoint,← iterate_add_apply]
  exact p.path _ (by omega)

theorem passage_defined (h₁ : Motion f V k x y) (h₂ : Motion f V k' z w)
    (ht : Travel f V n y w) (he : (n:ℤ)+k = (m:ℤ)+k') : Defined f V m x := by
  rcases h₁ with ⟨i,hi,hu⟩|⟨i,hi,hu⟩ <;> rcases h₂ with ⟨j,hj,hv⟩|⟨j,hj,hv⟩
  · exact initial_part (CylinderGerm.travel_add hu ht) (by omega)
  · exact initial_part (CylinderGerm.travel_add (CylinderGerm.travel_add hu ht) hv) (by omega)
  · exact remove_start ht hu (by omega)
  · exact remove_start (CylinderGerm.travel_add ht hv) hu (by omega)

/-- No bound on either integer shift. The central cuts are used solely
to deduce nonnegativity in physical time. -/
theorem between (q : Full h V a s U B l E) (g : Rotated s b (projection s E) φ)
    (hv : MapsTo U (band B) V) (ht : transition s b φ x y)
    (htime : elapsed s b l E φ x y = m)
    (hx : x+k ∈ band B) (hy : y+k' ∈ band B)
    (hl : (x+k).re ≤ 3) (hu : 2 ≤ (y+k').re) :
    ∃ n : ℕ, (n:ℤ)+k = (m:ℤ)+k' ∧
      Travel (twist h (turn a)) V n (U (x+k)) (U (y+k')) := by
  obtain ⟨i,w,hw,_,_,he⟩ := resolve_lift q g ht
  have hh : (E i w - w + l + y - x).re = (m:ℂ).re := congrArg Complex.re (he.symm.trans htime)
  simp only [sub_re,add_re,natCast_re] at hh
  rw [add_re,intCast_re] at hl hu
  have he' : (k:ℝ) ≤ (m:ℝ)+k' := by
    linarith [(q.patch.range _ _ hw).1,hw.1.2,Nat.cast_nonneg (α := ℝ) l]
  have hi : k ≤ (m:ℤ)+k' := by exact_mod_cast he'
  let n := ((m:ℤ)+k'-k).toNat
  have hn : (n:ℤ)+k = (m:ℤ)+k' := by unfold n;omega
  refine ⟨n,hn,marked_cuts q g ht htime hn hv hx hy ?_ ?_⟩
  · rwa [add_re,intCast_re]
  rwa [add_re,intCast_re]

end LeanLibrary.CriticalUnion
