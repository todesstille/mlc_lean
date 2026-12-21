module

public import LeanLibrary.ComplexDynamics.Schleicher.WakeOrder

/-! Extension of parabolic wake comparisons across the frontier and all
interior components of the Mandelbrot set. -/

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

/-- Local constancy in the complement of the root turns equality on
parabolic samples into equality on all of M. No interior component is
assumed to contain any hyperbolic parameter. -/
theorem parabolic_test (g : Q ≠ cusp) {D : mandelbrotSet → Prop}
    (ho : ∀ x : mandelbrotSet, (x:ℂ) ≠ Q.point → ∀ᶠ y in 𝓝 x, D y ↔ D x)
    (ht : ∀ R : Root, R ≠ Q → ∀ hr : R.point ∈ mandelbrotSet, D ⟨R.point,hr⟩)
    (x : mandelbrotSet) (hx : (x:ℂ) ≠ Q.point) : D x := by
  let F (z : ℂ) := ∀ hz : z ∈ mandelbrotSet, D ⟨z,hz⟩
  have ha (z : ℂ) (hz : z ∈ mandelbrotSet) : F z ↔ D ⟨z,hz⟩ :=
    ⟨fun h => h hz,fun h _ => h⟩
  have hf (z : ℂ) (hz : z ≠ Q.point) : ∀ᶠ w in 𝓝 z, F w ↔ F z := by
    by_cases hm : z ∈ mandelbrotSet
    · have hp : ∀ᶠ w in 𝓝[mandelbrotSet] z, F w ↔ F z := by
        rw [nhdsWithin_eq_map_subtype_coe hm,eventually_map]
        filter_upwards [ho ⟨z,hm⟩ hz] with y hy
        exact (ha _ y.2).trans (hy.trans (ha _ hm).symm)
      by_cases hi : z ∈ interior mandelbrotSet
      · rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at hp
      have hd : z ∈ closure (range Root.point) := by
        have h := Root.cusp.closure_products
        simp only [cusp_tune,cusp_locus] at h
        rw [h]
        exact ⟨subset_closure hm,hi⟩
      have hk := eventually_nhdsWithin_iff.mp hp
      obtain ⟨v,⟨R,rfl⟩,he,hv⟩ := ((mem_closure_iff_frequently.mp hd).and_eventually
        (hk.and (eventually_ne_nhds hz))).exists
      have hr := isClosed_mandelbrotSet.frontier_subset (root_enters_frontier R.parabolic)
      have hd' := (he hr).mp ((ha _ hr).mpr (ht R (fun e => hv (congrArg Root.point e)) _))
      filter_upwards [hk] with y hy
      exact iff_of_true (fun hy' => (hy hy').mpr hd' hy') hd'
    filter_upwards [isClosed_mandelbrotSet.isOpen_compl.mem_nhds hm] with y hy
    exact iff_of_true (fun h => (hy h).elim) (fun h => (hm h).elim)
  have hn : cusp.point ≠ Q.point := fun e => g (point_injective e).symm
  have he := (SectorExterior.punctured_plane Q.point).induction₂ (fun u v => F v ↔ F u)
    (fun z hz => (hf z hz).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ hu hv => hv.trans hu) (fun _ _ _ _ he => he.symm)
    (show cusp.point ∈ ({Q.point}ᶜ : Set ℂ) from hn) (show (x:ℂ) ∈ ({Q.point}ᶜ : Set ℂ) from hx)
  exact (ha _ x.2).mp (he.mpr (fun h => ht _ g.symm h))

theorem side_local (g : Q ≠ cusp) (x : mandelbrotSet) (hne : (x:ℂ) ≠ Q.point) :
    ∀ᶠ y : mandelbrotSet in 𝓝 x, (y:ℂ) ∈ side g ↔ (x:ℂ) ∈ side g := by
  by_cases hx : (x:ℂ) ∈ side g
  · filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((wake_open (frame g).wake).mem_nhds hx)] with y hy
    exact iff_of_true hy hx
  have hn : (x:ℂ) ∉ closure (side g) := by
    intro ht
    have hh : (x:ℂ) ∈ closedWake (frame g).a (frame g).b Q.point := ⟨x.2,ht⟩
    rw [wake_formula (frame g).wake] at hh
    exact hx (hh.resolve_left hne).2
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (isClosed_closure.isOpen_compl.mem_nhds hn)] with y hy
  exact iff_of_false (fun h => hy (subset_closure h)) hx

theorem onM_root_iff (P Q : Root) (x : mandelbrotSet) :
    (P.onM x : ℂ) = (P.tune Q).point ↔ (x:ℂ) = Q.point := by
  have hq := isClosed_mandelbrotSet.frontier_subset (root_enters_frontier Q.parabolic)
  rw [← Root.onM_root P Q hq]
  exact ⟨fun h => congrArg Subtype.val
    (P.closedEmbedding_onM.injective (Subtype.ext h)),
    fun h => congrArg (fun z => (P.onM z:ℂ)) (Subtype.ext h)⟩

theorem tip_outside (g : Q ≠ cusp) : Q.point ∉ side g :=
  fun h => (wake_wall (frame g).wake).2.2 (isOpen_iff_mem_nhds.mp
    (wake_open (frame g).wake) _ h |> mem_interior_iff_mem_nhds.mpr)

/-- A wake test before tuning is exactly the wake test with the
prefixed root after tuning. This covers the tip itself. -/
theorem tune_side (h : P ≠ cusp) (g : Q ≠ cusp) (x : mandelbrotSet) :
    (P.onM x : ℂ) ∈ side (nonunit_tune h Q) ↔ (x:ℂ) ∈ side g := by
  by_cases hx : (x:ℂ) = Q.point
  · rw [(onM_root_iff P Q x).mpr hx,hx]
    exact iff_of_false (tip_outside _) (tip_outside _)
  apply parabolic_test g (D := fun y => (P.onM y : ℂ) ∈ side (nonunit_tune h Q) ↔
    (y:ℂ) ∈ side g) _ _ x hx
  · intro y hy
    filter_upwards [side_local g y hy,P.closedEmbedding_onM.continuous.continuousAt.eventually
      (side_local (nonunit_tune h Q) (P.onM y) (mt (onM_root_iff P Q y).mp hy))] with z hz ht
    exact iff_congr ht hz
  · intro R hn hr
    rw [Root.onM_root P R hr]
    exact root_side_tune h g hn

end LeanLibrary.Schleicher
