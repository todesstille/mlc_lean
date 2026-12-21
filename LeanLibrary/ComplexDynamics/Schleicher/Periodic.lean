module

public import LeanLibrary.ComplexDynamics.Schleicher.WakeTransfer

/-! Periodic ray pairs, defined in the physical parameter plane, and
their characterization by opposite wake sides. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Schleicher

open Complex Function Set Filter Metric Topology
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.ClosedParameters
open LeanLibrary.CompactSides LeanLibrary.FiniteFrontierTests LeanLibrary.ParameterRayCuts
open LeanLibrary.MandelbrotConnected LeanLibrary.Tuning

variable {x y z u v r s : ℂ} {B U M : Set ℂ}
open LeanLibrary.MandelbrotUniformization LeanLibrary.ParameterHeight LeanLibrary.ParameterLevels
open LeanLibrary.ParameterContinuity LeanLibrary.ExternalUniformization LeanLibrary.DiskRadical
open LeanLibrary.GreenContinuity LeanLibrary.ExternalCoordinate LeanLibrary.ExternalEscape
open LeanLibrary.MarkedWake LeanLibrary.WakeBoundary LeanLibrary.ClosedWake LeanLibrary.WakePeriods
open LeanLibrary.CharacteristicGap LeanLibrary.PeriodicParameterPair LeanLibrary.WakeSeparation
open LeanLibrary.ParabolicRoots LeanLibrary.ExternalUniformization LeanLibrary.MovingRayTurn
open LeanLibrary.Tuning.Root LeanLibrary.SatelliteNesting LeanLibrary.FourRayReturn
variable {P Q R : Root} {α β γ δ : ℝ} {a b c d w : ℂ} {m n : ℕ}
open LeanLibrary.GapComponent LeanLibrary.OrbitCut LeanLibrary.FiniteRayCuts LeanLibrary.SectorCoordinates
open LeanLibrary.GapParameters LeanLibrary.TwoWakeSides LeanLibrary.NeutralChords
open LeanLibrary.TrappedReturn LeanLibrary.ReturnLocus LeanLibrary.MilnorGeometry
open LeanLibrary.RayExceptions LeanLibrary.ParabolicAccessPeriod LeanLibrary.CommonParameterTip
open LeanLibrary.ParameterFibers LeanLibrary.PeriodicLanding LeanLibrary.RationalLanding

/-- Only periodic rays, with separation in the complement of the
actual closed traces. There is no chord in this predicate. -/
def PeriodicCut (x y : ℂ) : Prop :=
  ∃ r : ℂ, ∃ u ∈ parameterAccess r, ∃ v ∈ parameterAccess r, u ≠ v ∧
    x ≠ r ∧ y ≠ r ∧ y ∉ connectedComponentIn (closedTrace u r ∪ closedTrace v r)ᶜ x

def Opposite (g : Q ≠ cusp) (x y : ℂ) : Prop :=
  x ≠ Q.point ∧ y ≠ Q.point ∧ ¬ (x ∈ side g ↔ y ∈ side g)

theorem off_wall (_hw : WakeData α β m w) (hx : x ∈ mandelbrotSet) (hn : x ≠ w) :
    x ∈ (wakeBoundary α β w)ᶜ :=
  fun h => h.elim (away_from_trace (direction_norm _) hx hn)
    (away_from_trace (direction_norm _) hx hn)

theorem component_test (hw : WakeData α β m w)
    (hx : x ∈ mandelbrotSet) (hy : y ∈ mandelbrotSet) (hn : x ≠ w) (hm : y ≠ w) :
    y ∈ connectedComponentIn (wakeBoundary α β w)ᶜ x ↔
      (x ∈ openWake α β w ↔ y ∈ openWake α β w) := by
  obtain ⟨_,_,_,hg,hc⟩ := hw.witness
  obtain ⟨he,hd,_⟩ := wake_sides hg hc hw.left hw.right
  have hh := off_wall hw hx hn
  have hh' := off_wall hw hy hm
  constructor
  · intro h
    constructor
    · intro h₁
      rwa [← connectedComponentIn_eq h₁] at h
    · intro h₁
      have hh'' := mem_connectedComponentIn hh
      rwa [connectedComponentIn_eq h,← connectedComponentIn_eq h₁] at hh''
  · intro h
    by_cases h₁ : x ∈ openWake α β w
    · rw [← connectedComponentIn_eq h₁]
      exact h.mp h₁
    rw [he] at hh hh'
    rw [← connectedComponentIn_eq (show x ∈ otherWake α β w from hh.resolve_left h₁)]
    exact hh'.resolve_left (mt h.mpr h₁)

private theorem pair_root (hu : u ∈ parameterAccess r) (hv : v ∈ parameterAccess r)
    (hne : u ≠ v) : ∃ (Q : Root) (g : Q ≠ cusp), Q.point = r ∧
      closedTrace u r ∪ closedTrace v r = wakeBoundary (frame g).a (frame g).b Q.point := by
  obtain ⟨p,hp,h⟩ := hu.2
  obtain ⟨n,_,S,hS,_⟩ := (PeriodicParameterLanding.landing_parabolic hp h hu.1).2.2
  let Q : Root := ⟨r,n,hS.2.2⟩
  have g : Q ≠ cusp := by
    intro he
    have hr : r = 1/4 := congrArg Root.point he
    rw [hr,cusp_access] at hu hv
    exact hne ((mem_singleton_iff.mp hu).trans (mem_singleton_iff.mp hv).symm)
  refine ⟨Q,g,rfl,?_⟩
  have he : parameterAccess r = {direction (frame g).a,direction (frame g).b} :=
    root_access (frame g).wake
  rw [he,mem_insert_iff,mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (hne rfl).elim
  · rfl
  · exact union_comm _ _
  · exact (hne rfl).elim

theorem periodic_iff (hx : x ∈ mandelbrotSet) (hy : y ∈ mandelbrotSet) :
    PeriodicCut x y ↔ ∃ (Q : Root) (g : Q ≠ cusp), Opposite g x y := by
  constructor
  · rintro ⟨r,u,hu,v,hv,hn,hs,ht,h⟩
    obtain ⟨Q,g,rfl,he⟩ := pair_root hu hv hn
    rw [he] at h
    exact ⟨Q,g,hs,ht,mt (component_test (frame g).wake hx hy hs ht).mpr h⟩
  rintro ⟨Q,g,hs,ht,h⟩
  have hg := (root_portrait (frame g).wake).2.choose_spec
  refine ⟨_,_,ray_mem g false,_,ray_mem g true,?_,hs,ht,
    mt (component_test (frame g).wake hx hy hs ht).mp h⟩
  exact fun e => hg.lower.ne (gap_injective hg.upper (left_mem_Icc.mpr hg.lower.le)
    (right_mem_Icc.mpr hg.lower.le) e)

theorem periodic_rational (hu : u ∈ parameterAccess r) :
    ∃ a : ℚ, direction (a:ℝ) = u := by
  obtain ⟨p,hp,h⟩ := hu.2
  obtain ⟨t,_,rfl⟩ := normalized_direction h.1
  obtain ⟨k,hk⟩ := PeriodicSpacing.period_integer (d := -t) (p := p)
    (by rw [neg_neg,angle_power]; exact h.2)
  have he : (2:ℝ)^p - 1 ≠ 0 := sub_ne_zero.mpr
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hp.ne').ne'
  refine ⟨-(k:ℚ)/(2^p-1),congrArg direction ?_⟩
  push_cast
  apply (div_eq_iff he).mpr
  rw [← hk]
  ring

theorem PeriodicCut.separates (hx : x ∈ mandelbrotSet) (hy : y ∈ mandelbrotSet)
    (h : PeriodicCut x y) : Separates x y := by
  obtain ⟨r,u,hu,v,hv,hn,hs,ht,h⟩ := h
  obtain ⟨a,rfl⟩ := periodic_rational hu
  obtain ⟨b,rfl⟩ := periodic_rational hv
  refine ⟨_,⟨a,b,r,r,{r},hn,hu.1,hv.1,Or.inl ⟨rfl,rfl⟩,
    (union_eq_self_of_subset_right (singleton_subset_iff.mpr (Or.inl (Or.inl rfl)))).symm⟩,
    ?_,?_,h⟩
  · exact fun he => he.elim (away_from_trace (direction_norm _) hx hs)
      (away_from_trace (direction_norm _) hx hs)
  · exact fun he => he.elim (away_from_trace (direction_norm _) hy ht)
      (away_from_trace (direction_norm _) hy ht)

end LeanLibrary.Schleicher
