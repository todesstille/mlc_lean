module

public import LeanLibrary.ComplexDynamics.MarkedHorn.Rewind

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

theorem quarter (d : Disk f w R) (hy : ‖y-f w‖ < R*‖deriv f w‖/4) :
    y ∈ f '' ball w R := by
  have hr := d.positive
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') d.regular
  have ht : (y-f w)/((R:ℂ)*deriv f w) ∈ ball (0:ℂ) (1/4) := by
    rw [mem_ball_zero_iff,norm_div,div_lt_iff₀ (norm_pos_iff.mpr hn),norm_mul,norm_real,
      Real.norm_eq_abs,abs_of_pos hr]
    linarith
  obtain ⟨v,hv,he⟩ := Complex.ball_one_fourth_subset_image_of_isSchlicht d.schlicht ht
  exact ⟨_,(LeanLibrary.AbelDistortion.rescale_maps (w := w) hr).1 hv,
    sub_left_inj.mp ((div_left_inj₀ hn).mp he)⟩

theorem half (d : Disk f x r) (hy : y ∈ ball x (r/2)) :
    ‖f y-f x‖ ≤ 2*r*‖deriv f x‖ := by
  have hr := d.positive
  have he := (d.bounds (ball_subset_ball (by linarith : r/2 ≤ r) hy)).2
  rw [mem_ball,dist_eq_norm] at hy
  have hh : ‖y-x‖/r < 1/2 := by rw [div_lt_iff₀ hr];linarith
  have ht : (1:ℝ)/4 ≤ (1-‖y-x‖/r)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left ht (norm_nonneg (f y-f x)),
    mul_le_mul_of_nonneg_right hy.le (norm_nonneg (deriv f x))]

theorem fits (p : Disk f x r) (q : Disk g w ((m:ℝ)/2)) (he : f x = g w)
    (hb : 16*r*‖deriv f x‖ < (m:ℝ)*‖deriv g w‖) :
    MapsTo f (ball x (r/2)) (g '' ball w ((m:ℝ)/2)) := by
  intro y hy
  apply quarter q
  rw [← he]
  linarith [half p hy]

def reachable (h g : ℂ → ℂ) (V : Set ℂ) (C : ℝ) :=
  {z | ∃ n : ℕ, ∃ w ∈ outlet C, HornEntrance.follows h V n (g w) ∧ h^[n] (g w) = z}

/-- A lift over the half disk lies completely inside a single translated
repelling chart after sufficiently many extra inverse steps. -/
theorem spread (d : RegularBase h V A) (q : Repeller h g C)
    (hv : MapsTo g (outlet C) V) (hr : 0 < r) (hb : ball x r ⊆ A)
    (hx : x ∈ reachable h g V C) :
    ∃ n f, ReturnDisk h f V A n x r ∧ MapsTo f (ball x (r/2)) (g '' outlet C) := by
  obtain ⟨n,w,hw,hp,he⟩ := hx
  obtain ⟨f,hf,hi⟩ := d.pull hr hb hp he
  have hg := norm_pos_iff.mpr (repeller_regular q hw)
  obtain ⟨m,hm,hm'⟩ := ((q.toChart.disks w).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (16*r*‖deriv f x‖/‖deriv g w‖)))).exists
  obtain ⟨u,hu,hu',hd⟩ := rewind d q hv hw hf hi m
  have ht : 16*r*‖deriv u x‖ < (m:ℝ)*‖deriv g (w-m)‖ := by
    have hh := congrArg (fun z : ℂ => ‖z‖) hd
    simp only [norm_mul] at hh
    apply lt_of_mul_lt_mul_right _ hg.le
    rw [mul_assoc,hh,← mul_assoc]
    have ha := mul_lt_mul_of_pos_right ((div_lt_iff₀ hg).mp hm') (norm_pos_iff.mpr hm.regular)
    linarith
  refine ⟨_,u,hu,(fits hu.disk hm hu' ht).mono_right (image_mono ?_)⟩
  intro z hz
  have hh := (abs_re_le_norm _).trans_lt (mem_ball_iff_norm.mp hz)
  rw [sub_re,sub_re,natCast_re] at hh
  change z.re < C
  linarith [(abs_lt.mp hh).2,show w.re < C from hw,Nat.cast_nonneg (α := ℝ) m]

theorem reach_ball (d : RegularBase h V A) (q : Repeller h g C)
    (hv : MapsTo g (outlet C) V) (hr : 0 < r) (hb : ball x r ⊆ A)
    (hx : x ∈ reachable h g V C) : ball x (r/2) ⊆ reachable h g V C := by
  obtain ⟨n,f,hf,ht⟩ := spread d q hv hr hb hx
  intro y hy
  obtain ⟨w,hw,he⟩ := ht hy
  have hy' := ball_subset_ball (by linarith : r/2 ≤ r) hy
  exact ⟨n,w,hw,by rw [he];exact hf.path _ hy',by rw [he];exact hf.right _ hy'⟩

theorem reach_domain (d : RegularBase h V A) (q : Repeller h g C)
    (hv : MapsTo g (outlet C) V) (ho : IsOpen A) (hc : IsPreconnected A)
    (hi : (A ∩ g '' outlet C).Nonempty) : A ⊆ reachable h g V C := by
  have opens {z : ℂ} (ha : z ∈ A) (hx : z ∈ reachable h g V C) :
      z ∈ interior (reachable h g V C) := by
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho z ha
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (ball_mem_nhds z (half_pos hr)) (reach_ball d q hv hr hb hx))
  obtain ⟨_,hy,w,hw,rfl⟩ := hi
  have hs : A ⊆ interior (reachable h g V C) := by
    apply hc.subset_of_closure_inter_subset isOpen_interior
      ⟨_,hy,opens hy ⟨0,w,hw,fun _ hl => by omega,rfl⟩⟩
    rintro z ⟨hz,ha⟩
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho z ha
    obtain ⟨x,hx,hx'⟩ := Metric.mem_closure_iff.mp hz (r/4) (by linarith)
    have hc' : ball x (r/2) ⊆ ball z r := by
      intro y h'
      rw [mem_ball] at h' ⊢
      linarith [dist_triangle y x z,dist_comm x z]
    apply opens ha
    exact reach_ball d q hv (half_pos hr) (hc'.trans hb) (interior_subset hx)
      (by rw [mem_ball];linarith)
  exact hs.trans interior_subset

end LeanLibrary.MarkedHorn
