module

public import LeanLibrary.ComplexDynamics.MarkedHorn.Limit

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

/-- A disk over a regular domain can be lifted one step through any
specified point. Earlier orbit points lie in the true domain V. -/
structure RegularBase (h : ℂ → ℂ) (V A : Set ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ h V
  lift : ∀ {x y : ℂ} {r : ℝ} {f : ℂ → ℂ}, Disk f x r →
    MapsTo f (ball x r) A → y ∈ V → h y = f x →
    ∃ p, Disk p x r ∧ p x = y ∧ MapsTo p (ball x r) (V ∩ A) ∧
      ∀ z ∈ ball x r, h (p z) = f z

structure ReturnDisk (h f : ℂ → ℂ) (V A : Set ℂ) (n : ℕ) (x : ℂ) (r : ℝ) : Prop where
  disk : Disk f x r
  image : MapsTo f (ball x r) A
  path : ∀ z ∈ ball x r, HornEntrance.follows h V n (f z)
  right : ∀ z ∈ ball x r, h^[n] (f z) = z

theorem RegularBase.more (d : RegularBase h V A) (p : ReturnDisk h f V A n x r)
    (hy : y ∈ V) (he : h y = f x) :
    ∃ u, ReturnDisk h u V A (n+1) x r ∧ u x = y ∧
      deriv h y * deriv u x = deriv f x := by
  obtain ⟨u,hu,hi,hv,hf⟩ := d.lift p.disk p.image hy he
  refine ⟨u,⟨hu,fun _ hz => (hv hz).2,?_,?_⟩,hi,?_⟩
  · intro z hz l hl
    cases l with
    | zero => exact (hv hz).1
    | succ m =>
      rw [iterate_succ_apply,hf _ hz]
      exact p.path z hz _ (by omega)
  · intro z hz
    rw [iterate_succ_apply,hf _ hz,p.right z hz]
  · have hc := (d.analytic _ (hv (mem_ball_self hu.positive)).1).differentiableAt.hasDerivAt.comp
      x (hu.analytic _ (mem_ball_self hu.positive)).differentiableAt.hasDerivAt
    rw [hi] at hc
    exact (hc.congr_of_eventuallyEq
      (show f =ᶠ[𝓝 x] h ∘ u from Eventually.mono (isOpen_ball.eventually_mem (mem_ball_self hu.positive))
        fun z hz => (hf _ hz).symm)).deriv.symm

theorem RegularBase.pull (d : RegularBase h V A) (hr : 0 < r) (hb : ball x r ⊆ A)
    (hp : HornEntrance.follows h V n y) (he : h^[n] y = x) :
    ∃ f, ReturnDisk h f V A n x r ∧ f x = y := by
  induction n generalizing y with
  | zero =>
    exact ⟨id,⟨⟨hr,analyticOnNhd_id,injOn_id _⟩,fun _ hz => hb hz,
      fun _ _ _ l => by omega,fun _ _ => rfl⟩,he.symm⟩
  | succ n ih =>
    rw [iterate_succ_apply] at he
    obtain ⟨f,hf,hx⟩ := ih (y := h y) (fun l hl => by
      rw [← iterate_succ_apply];exact hp (l+1) (by omega)) he
    obtain ⟨u,hu,hi,_⟩ := d.more hf (hp 0 (Nat.zero_lt_succ _)) hx.symm
    exact ⟨u,hu,hi⟩

theorem repeller_regular (q : Repeller h g C) (hw : w ∈ outlet C) :
    deriv g w ≠ 0 :=
  (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (q.regular _ hw)).mp
    ⟨_,(outlet_open _).mem_nhds hw,q.injective⟩

theorem backward_jet (q : Repeller h g C) (hw : w ∈ outlet C) (hv : w+1 ∈ outlet C)
    (ha : AnalyticAt ℂ h (g w)) :
    deriv h (g w) * deriv g w = deriv g (w+1) := by
  have hh : h ∘ g =ᶠ[𝓝 w] fun z => g (z+1) := by
    filter_upwards [(outlet_open _).mem_nhds hw,
      (continuousAt_id.add_const (1:ℂ)).eventually ((outlet_open _).eventually_mem hv)]
      with z hz hz' using q.abel z hz hz'
  have hu := (q.regular _ hv).differentiableAt.hasDerivAt.comp w ((hasDerivAt_id' w).add_const 1)
  have he := (ha.differentiableAt.hasDerivAt.comp w
    (q.regular _ hw).differentiableAt.hasDerivAt).deriv
  rw [← he,hh.deriv_eq]
  rw [mul_one] at hu
  exact hu.deriv

theorem rewind (d : RegularBase h V A) (q : Repeller h g C)
    (hv : MapsTo g (outlet C) V) (hw : w ∈ outlet C)
    (p : ReturnDisk h f V A n x r) (he : f x = g w) (m : ℕ) :
    ∃ u, ReturnDisk h u V A (n+m) x r ∧ u x = g (w-m) ∧
      deriv u x * deriv g w = deriv f x * deriv g (w-m) := by
  induction m with
  | zero => exact ⟨f,p,by simpa,by simp⟩
  | succ m ih =>
    obtain ⟨u,hu,hx,hd⟩ := ih
    let v := w-((m+1:ℕ):ℂ)
    have h₁ : v ∈ outlet C := by
      change v.re < C
      unfold v;rw [sub_re,natCast_re]
      linarith [show w.re < C from hw,Nat.cast_nonneg (α := ℝ) (m+1)]
    have heq : v+1 = w-m := by unfold v;push_cast;ring
    have h₂ : v+1 ∈ outlet C := by
      rw [heq];change (w-(m:ℂ)).re < C
      rw [sub_re,natCast_re];linarith [show w.re < C from hw,Nat.cast_nonneg (α := ℝ) m]
    have h₃ := q.abel v h₁ h₂
    have h₄ := backward_jet q h₁ h₂ (d.analytic _ (hv h₁))
    rw [heq] at h₃ h₄
    obtain ⟨u',hu',hx',hj⟩ := d.more hu (hv h₁) (h₃.trans hx.symm)
    refine ⟨u',hu',hx',?_⟩
    have hn : deriv h (g v) ≠ 0 :=
      left_ne_zero_of_mul (h₄.symm ▸ repeller_regular q (heq ▸ h₂) :
        deriv h (g v) * deriv g v ≠ 0)
    apply mul_left_cancel₀ hn
    rw [← mul_assoc,hj,hd,← h₄]
    change _ = _ * (_ * deriv g v)
    ring

end LeanLibrary.MarkedHorn
