module

public import LeanLibrary.ComplexDynamics.HornRootScope.Result

/-! Pre-petals via the marked penultimate value (Kapiamba, 3.10, 4.1 and 4.14). -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedHorn
open LeanLibrary.HornAssembly
open LeanLibrary.HornExterior
open LeanLibrary.HighSheetLimit
open LeanLibrary.HornEntrance
open LeanLibrary.PrepetalTube
open LeanLibrary.ConicalTube
open LeanLibrary.PrepetalCone LeanLibrary.ConeCoincidence
open LeanLibrary.PassageLog LeanLibrary.PassageCrossing
open LeanLibrary.PrepetalCore
open LeanLibrary.SelectedInverse LeanLibrary.PrepetalCollar
open LeanLibrary.ReflectedPhysicalLimit
open LeanLibrary.LinkedBand LeanLibrary.AnalyticMotion
open LeanLibrary.MovingHornLog LeanLibrary.LowerHornLimit LeanLibrary.OutgoingRigidity
open LeanLibrary.PhysicalBand LeanLibrary.PhysicalLimit LeanLibrary.ParentContinuation
open LeanLibrary.LogarithmicCover LeanLibrary.SignedCriticalChart
open LeanLibrary.BandContinuation
open LeanLibrary.CriticalUnion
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


open LeanLibrary.OutgoingPassage LeanLibrary.OutletSelectionLimit

variable {F₀ F₁ G₀ U₀ U₁ Z₁ Y₀ : ℕ → ℂ → ℂ} {a₀ a₁ : ℕ → ℂ}
variable {M M₁ : ℕ → ℝ} {Ω : ℕ → Set ℂ} {k₀ : ℕ → ℤ}
variable {u₀ u₁ h₀ h₁ : ℂ → ℂ} {V₀ V₁ : Set ℂ} {H₁ : ℝ}

variable {i₁ : ℕ → ℂ}

variable {D₀ : ℕ → Set ℂ} {X Y₁ : ℕ → ℂ → ℂ} {u η : ℂ → ℂ}

variable {m₀ : ℕ → ℕ} {E₀ : ℂ → ℂ} {A₀ : ℝ} {S₁ : ℕ → Set ℂ} {E₁ : ℕ → ℂ → ℂ}

/-- Only the points before the terminal value have to be in the open domain. -/
theorem regular_before (b : BranchTransport.Family h V criticalValue F₀ X Ω)
    (hx : follows h V n x) (hy : ∀ l < n, h^[l] criticalValue ≠ h^[n] x) :
    deriv (h^[n]) x ≠ 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hv : x ∈ V := hx 0 (Nat.zero_lt_succ _)
    have hm : follows h V n (h x) := fun j hj => by
      rw [← iterate_succ_apply];exact hx _ (Nat.succ_lt_succ hj)
    simp only [iterate_succ_apply] at hy
    have hr : deriv h x ≠ 0 := by
      intro ht
      exact hy n n.lt_succ_self (congrArg (h^[n]) (b.critical _ hv ht).1.symm)
    rw [iterate_succ,deriv_comp _ (actual_iterate b hm).1.analytic.differentiableAt
      (b.analytic _ hv).differentiableAt]
    exact mul_ne_zero (ih hm (fun l hl => hy l (by omega))) hr

/-- A marked boundary value can be used without evaluating h there. -/
structure Mark (h g : ℂ → ℂ) (V : Set ℂ) (C : ℝ) (t : ℂ) (n : ℕ) (x y : ℂ) : Prop where
  start : x+t-n ∈ outlet C
  path : follows h V n (g (x+t-n))
  hit : gate h g t n x = y
  avoids : ∀ l < n, h^[l] criticalValue ≠ y

theorem Mark.regular (b : BranchTransport.Family h V criticalValue F₀ X Ω)
    (r : Repeller h g C) (hx : Mark h g V C t n x y) :
    deriv (gate h g t n) x ≠ 0 := by
  have hg := r.regular _ hx.start
  have hr := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hg).mp
    ⟨_,(outlet_open _).mem_nhds hx.start,r.injective⟩
  let f := fun z : ℂ => z+t-n
  have hf : HasDerivAt f 1 x := ((hasDerivAt_id' x).add_const t).sub_const _
  have hh := (actual_iterate b hx.path).1.analytic
  have he := (hh.differentiableAt.hasDerivAt.comp x (hg.differentiableAt.hasDerivAt.comp (h := f) x hf)).deriv
  change deriv (h^[n] ∘ (g ∘ f)) x ≠ 0
  rw [he]
  exact mul_ne_zero (regular_before b hx.path (by simpa only [← hx.hit,gate] using hx.avoids)) (mul_ne_zero hr one_ne_zero)

theorem Mark.motion (b : BranchTransport.Family h V criticalValue F₀ X Ω)
    (hx : Mark h g V C t n x y) (hc : Tendsto (offset m₀ a₀) atTop (𝓝 t))
    (hu : ∀ w ∈ outlet C, Moves (OutletSelectionLimit.shifted a₀ U₀) g w) :
    Moves (gates F₀ U₀ m₀ n) (gate h g t n) x ∧
    ∀ᶠ p in AnalyticMotion.along x,
      follows (F₀ p.1) (Ω p.1) n (U₀ p.1 (p.2+(m₀ p.1:ℂ)-n)) := by
  have hm := entry_motion hc (hu _ hx.start)
  have he := actual_iterate b hx.path
  exact ⟨he.1.comp (f := fun z => g (z+t-n)) (x := x) hm,hm.limit.pair.eventually he.2⟩

theorem inverse_at_mark (hs : Sign s) (hf : Moves F₀ f x)
    (hd : deriv f x ≠ 0) (he : f x = b)
    {P₀ : ℕ → ℂ → Prop} (hp : ∀ᶠ p in AnalyticMotion.along x, P₀ p.1 p.2) :
    ∃ u : ℂ → ℂ, u b = x ∧ LeanLibrary.MultiplierRegularity.Coordinate f x u ∧
    Moves (passage s F₀ u) (liftPoint s ∘ u) b ∧
    ∃ r > 0, ∀ᶠ i in atTop, Disk (passage s F₀ u i) b r ∧
      ∀ z ∈ ball b r, let y := pick F₀ u (fun _ => id) i z; F₀ i y = z ∧ P₀ i y := by
  obtain ⟨u,hu⟩ := LeanLibrary.MultiplierRegularity.coordinate_of_regular hf.analytic hd
  have hx := hu.left.self_of_nhds
  have hr := hu.right
  have ha := hu.inverse
  have hi := hu.inverse_univalent
  rw [he] at hx hr ha hi
  obtain ⟨hm,hq⟩ := SelectedInverse.solve (u := u) (z := b)
    (show Moves F₀ f (u b) by rwa [hx]) (by rwa [hx]) ha.continuousAt
    (AnalyticMotion.stationary analyticAt_id) hr
  have he' : Moves (passage s F₀ u) (liftPoint s ∘ u) b :=
    (AnalyticMotion.stationary (show AnalyticAt ℂ (liftPoint s) (u b) from
      analyticAt_const.mul analytic_cylinder)).comp (f := u) (x := b) hm
  obtain ⟨D,hD,hD'⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero
    (show AnalyticAt ℂ (liftPoint s) (u b) from analyticAt_const.mul analytic_cylinder)).mpr
      (lift_regular hs _)
  obtain ⟨A,hA,hA'⟩ := hi
  have hd' := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero he'.analytic).mp
    ⟨A ∩ u ⁻¹' D,inter_mem hA (ha.continuousAt hD),
      hD'.comp (hA'.mono inter_subset_left) (fun _ h => h.2)⟩
  obtain ⟨r,hr',hdisk⟩ := SelectedInverse.disk he' hd'
  rw [← hx] at hp
  obtain ⟨V,hV,hv,hf'⟩ := AnalyticMotion.unpack (x := b)
    (P := fun i z => F₀ i (pick F₀ u (fun _ => id) i z) = z ∧ P₀ i (pick F₀ u (fun _ => id) i z))
    (hq.and (hm.limit.pair.eventually hp) |>.mono fun p h => ⟨h.1.1,h.2⟩)
  obtain ⟨δ,hδ,hi'⟩ := Metric.isOpen_iff.mp hV _ hv
  have hsub : ball b (min r δ) ⊆ ball b r := ball_subset_ball (min_le_left ..)
  have ht := lt_min hr' hδ
  refine ⟨u,hx,hu,he',_,ht,?_⟩
  filter_upwards [hdisk,hf'] with i hb hb'
  refine ⟨⟨ht,hb.analytic.mono hsub,hb.injective.mono hsub⟩,?_⟩
  intro z hz
  have hz' := hb' z (hi' (ball_subset_ball (min_le_right r δ) hz))
  exact hz'

structure Stops (s : ℂ) (F U : ℂ → ℂ) (S : Set ℂ) (n : ℕ) (B r K : ℝ)
    (y : ℂ) (E₀ : ℂ → ℂ) : Prop where
  disk : Disk E₀ y r
  access : ∀ z ∈ ball y r, ∃ w ∈ interior (band B), B-K ≤ w.re ∧
    liftPoint s w = E₀ z ∧ follows F S n (U w) ∧ F^[n] (U w) = z

theorem stops (b : BranchTransport.Family h V criticalValue F₀ X Ω)
    (r : Repeller h g (1-C)) (hx : Mark h g V (1-C) t n x y)
    (hc : Tendsto (offset m₀ a₀) atTop (𝓝 t)) (hs : Sign s)
    (hg : Tendsto (fun i => (a₀ i)⁻¹.re) atTop atTop)
    (hu : ∀ w ∈ outlet (1-C), Moves (OutletSelectionLimit.shifted a₀ U₀) g w) :
    ∃ u E K, u y = x ∧ LeanLibrary.MultiplierRegularity.Coordinate (gate h g t n) x u ∧
      Moves E (liftPoint s ∘ u) y ∧
      ∃ δ > 0, ∀ᶠ i in atTop, Stops s (F₀ i) (U₀ i) (Ω i) n
        (width a₀ C i) δ K y (E i) := by
  let K := 2-C-(x+t-n).re
  have ha : ∀ᶠ p in AnalyticMotion.along x,
      width a₀ C p.1-K ≤ (p.2+(m₀ p.1:ℂ)-n).re := by
    have hh : Tendsto (fun p : ℕ × ℂ => (p.2+offset m₀ a₀ p.1-n).re)
        (AnalyticMotion.along x) (𝓝 (x+t-n).re) :=
      continuous_re.continuousAt.tendsto.comp
        ((AnalyticMotion.point_limit.add (hc.comp AnalyticMotion.index_limit)).sub_const _)
    filter_upwards [hh.eventually (lt_mem_nhds (show (x+t-n).re-1 < (x+t-n).re by linarith))] with p hp
    simp only [HornEntrance.offset,sub_re,add_re] at hp
    simp only [width,K,sub_re,add_re]
    linarith
  have hm := hx.motion b hc hu
  obtain ⟨u,hux,hcoord,hE,δ,hδ,he⟩ := inverse_at_mark hs hm.1
    (hx.regular b r) hx.hit
    (P₀ := fun i y => y+(m₀ i:ℂ)-n ∈ interior (band (width a₀ C i)) ∧
      width a₀ C i-K ≤ (y+(m₀ i:ℂ)-n).re ∧
      follows (F₀ i) (Ω i) n (U₀ i (y+(m₀ i:ℂ)-n)))
    ((band_start hx.start hc hg).and (ha.and hm.2))
  refine ⟨u,_,K,hux,hcoord,hE,δ,hδ,?_⟩
  filter_upwards [he] with i hi
  refine ⟨hi.1,fun z hz => ?_⟩
  obtain ⟨hy,hb,hl,hf⟩ := hi.2 z hz
  refine ⟨_,hb,hl,?_,hf,hy⟩
  have hv := PhysicalBand.translated hs (pick (gates F₀ U₀ m₀ n) u (fun _ => id) i z)
    ((m₀ i:ℤ)-n)
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,← add_sub_assoc] at hv
  exact hv

end LeanLibrary.MarkedHorn
