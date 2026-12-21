module

public import LeanLibrary.ComplexDynamics.ChildLift.Analytic

/-! ChildLift — Bottom. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ChildLift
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

def bottom (P : ℝ) : Filter ℂ := Filter.comap Complex.im atBot ⊓ Filter.principal (band P)

theorem low_mem (P : ℝ) : ∀ᶠ z in bottom P, z ∈ band P :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

theorem low_im (P : ℝ) : Tendsto Complex.im (bottom P) atBot :=
  tendsto_inf_left tendsto_comap

theorem low_limit (u : NormalizedTransit.Normalized h a P Y) :
    Tendsto Y (bottom P) (𝓝 (fixedPt h a)) :=
  (u.ends (low_mem P)).2 (low_im P)

theorem low_cut {q : ℂ → Prop} (hq : ∀ᶠ z in bottom P, q z) :
    ∃ c : ℝ, ∀ z ∈ band P, z.im ≤ c → q z := by
  obtain ⟨c,hc⟩ := eventually_atBot.mp (eventually_comap.mp (eventually_inf_principal.mp hq))
  exact ⟨c,fun z hz h => hc z.im h z rfl hz⟩

theorem low_lift (L : Lift s (band P) Y Z) (u : NormalizedTransit.Normalized h a P Y)
    (hi : Input h a) : ∃ c, Tendsto Z (bottom P) (𝓝 c) := by
  let ξ := fixedPt h a
  let R := fun z => Y z / ξ
  have hn : ξ ≠ 0 := (fixed_location hi).1
  have hr : Tendsto R (bottom P) (𝓝 1) := by
    simpa only [div_self hn] using (show Tendsto Y (bottom P) (𝓝 ξ) from low_limit u).div_const ξ
  obtain ⟨c,hc⟩ := low_cut (hr.eventually (Complex.isOpen_slitPlane.eventually_mem
    Complex.one_mem_slitPlane))
  let T := band P ∩ {z : ℂ | z.im ≤ c}
  let F := fun z => factor s * Z z - Complex.log (R z)
  have ht : IsPreconnected T := ((convex_band P).inter (convex_halfSpace_im_le c)).isPreconnected
  have hf : ContinuousOn F T := by
    intro z hz
    have hu : ContinuousAt R z := (u.analytic z hz.1).continuousAt.div_const _
    exact (continuousWithinAt_const.mul ((L.cont z hz.1).mono inter_subset_left)).sub
      (hu.clog (hc z hz.1 hz.2)).continuousWithinAt
  have he (z : ℂ) (hz : z ∈ T) : Complex.exp (F z) = ξ / criticalValue := by
    have hne := (u.avoids hz.1).1
    unfold F
    rw [Complex.exp_sub,scale L hz.1,
      Complex.exp_log (Complex.slitPlane_ne_zero (hc z hz.1 hz.2))]
    unfold R
    field_simp [hne,hn,show criticalValue ≠ 0 by norm_num [criticalValue]]
  let x : ℂ := 1+c*Complex.I
  have hx : x ∈ T := by
    simpa [T,x,band,AttractingSector.target] using u.width
  have hr' := hr.clog Complex.one_mem_slitPlane
  rw [Complex.log_one] at hr'
  refine ⟨(F x + 0)/factor s,?_⟩
  apply (((tendsto_const_nhds (x := F x)).add hr').div_const (factor s)).congr'
  filter_upwards [low_mem P,(low_im P).eventually (eventually_le_atBot c)] with z hz hz'
  have heq : F x = F z := Complex.isCoveringMap_exp.constOn_of_comp ht hf
    (fun z hz y hy => Subtype.ext ((he z hz).trans (he y hy).symm)) hx ⟨hz,hz'⟩
  change (F x + Complex.log (R z)) / factor s = Z z
  rw [heq]
  unfold F
  rw [sub_add_cancel,mul_div_cancel_left₀ _ (nonzero L.sign)]

end LeanLibrary.ChildLift
