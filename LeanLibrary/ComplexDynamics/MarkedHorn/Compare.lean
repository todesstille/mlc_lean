module

public import LeanLibrary.ComplexDynamics.MarkedHorn.Last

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

/-- Uniform approach to the boundary mark, only inside the actual domains. -/
def Boundary (D₀ : ℕ → Set ℂ) (X : ℕ → ℂ → ℂ) (b : ℂ) : Prop :=
  ∀ ε > 0, ∃ T : ℝ, ∀ᶠ i in atTop, ∀ z ∈ D₀ i, T ≤ |z.im| → X i z ∈ ball b ε

theorem Boundary.restrict (h : Boundary D₀ X b)
    (hi : ∀ᶠ i in atTop, S₁ i ⊆ D₀ i) : Boundary S₁ X b := by
  intro ε he
  obtain ⟨T,ht⟩ := h ε he
  exact ⟨T,(ht.and hi).mono fun _ h _ hz => h.1 _ (h.2 hz)⟩

theorem Boundary.comp (h : Boundary D₀ X b) (he : Joint E₁ b x) :
    Boundary D₀ (fun i => E₁ i ∘ X i) x := by
  intro ε hε
  obtain ⟨A,ho,hb,hh⟩ := AnalyticMotion.unpack (x := b)
    (P := fun i z => E₁ i z ∈ ball x ε) (he.eventually (ball_mem_nhds x hε))
  obtain ⟨δ,hd,hi⟩ := Metric.isOpen_iff.mp ho _ hb
  obtain ⟨T,ht⟩ := h δ hd
  refine ⟨T,?_⟩
  filter_upwards [ht,hh] with i hp hq z hz h' using hq _ (hi (hp z hz h'))

theorem Boundary.zero (q : Series F₀ Ω a₀ s k₀ M M₁ R H G₀ U₀ U₁ Z₁ Y₀)
    (ha : Tendsto a₀ atTop (𝓝 0))
    (hn : ∀ᶠ i in atTop, ∀ z ∈ S₁ i, |z.re| ≤ A₀ + |z.im|/64) :
    Boundary S₁ (sheetAt F₀ a₀ G₀ U₀ H) 0 := by
  intro ε he
  have he' : Tendsto (fun i => 120*‖a₀ i‖) atTop (𝓝 0) := by
    simpa using ha.norm.const_mul 120
  refine ⟨cap H A₀ ε + 1,?_⟩
  filter_upwards [q,hn,he'.eventually (ge_mem_nhds he)] with i hi hn' hp z hz hh
  rw [mem_ball,dist_zero_right]
  exact lt_of_not_ge fun h => (not_lt_of_ge hh)
    (lt_add_of_le_of_pos (bounded hi.room hi.clear hi.principal he hp (hn' _ hz) h).1 one_pos)

/-- Comparison in a finite window on every bounded part of the logarithmic
image. Exactly one extra step is accounted for by Last.orbit. -/
theorem witness (d : Room h a U B H) (c : MarkedCut.Clear h a B U)
    (p : CriticalInverse.Principal h V G) (hs : Sign s)
    (st : Stops s (twist h (turn a)) U S₀ n B r K b E₀)
    (l : Last (twist h (turn a)) (joint h a G U H) j S₀ A b r)
    (hz : z ∈ A) (hh : z ∈ CriticalUnion.high H)
    (hl : 3 ≤ (z+1+m).re) (hu : (z+1+m).re ≤ D)
    (hd : D ≤ B) (hk : K ≤ D) (ht : (m:ℝ)+(n+1) ≤ D) :
    Window h a s U B D ((E₀ ∘ j) z) (liftPoint s z) := by
  obtain ⟨w,hw,hk',hp,_,he⟩ := l.orbit st hz
  have hv := ForwardReading.forward d c p (.inr hh) hl (hu.trans hd)
  refine ⟨w,_,m+(n+1),interior_subset hw,⟨?_,hu.trans hd⟩,by linarith,
    hu,by push_cast;linarith,hp,?_,?_⟩
  · change 1 ≤ (z+1+m).re;linarith
  · simpa only [Int.cast_add,Int.cast_one,Int.cast_natCast,← add_assoc] using
      PhysicalBand.translated hs z (1+(m:ℤ))
  rw [iterate_add_apply,he]
  exact hv.endpoint

theorem outside (q : Series F₀ Ω a₀ s k₀ M M₁ R H G₀ U₀ U₁ Z₁ Y₀)
    (hs : Sign s) (ht : Tendsto M atTop atTop)
    (he : Joint E₁ b x) (hb : ∀ᶠ i in atTop,
      Stops s (twist (F₀ i) (turn (a₀ i))) (U₀ i) (D₀ i) n (M i) r K b (E₁ i))
    (hl : ∀ᶠ i in atTop, Last (twist (F₀ i) (turn (a₀ i))) (sheetAt F₀ a₀ G₀ U₀ H i)
      (X i) (D₀ i) (S₁ i) b r)
    (hc : ∀ᶠ i in atTop, Chart (sheetAt F₀ a₀ G₀ U₀ H i) (S₁ i))
    (hn : ∀ᶠ i in atTop, ∀ z ∈ S₁ i, z ∈ CriticalUnion.high H ∧ |z.re| ≤ A₀ + |z.im|/64)
    (hx : Boundary S₁ X b) :
    Outside F₀ a₀ s U₀ M (fun i => readOn s (E₁ i ∘ X i) (S₁ i))
      (fun i z => E₁ i (z+b)) (fun i => (E₁ i ∘ X i) '' S₁ i) x := by
  have hv : Tendsto (fun p : ℕ × ℂ => p.2+b) (AnalyticMotion.along 0) (𝓝 b) := by
    simpa using (AnalyticMotion.point_limit (x := (0:ℂ))).add_const b
  refine ⟨hs,q.mono (fun _ h => h.clear.toNormalized),he.eval AnalyticMotion.index_limit hv,?_⟩
  intro ε hε
  obtain ⟨T,hT⟩ := hx ε hε
  obtain ⟨m,hm⟩ := exists_nat_ge (A₀+T/64+3)
  filter_upwards [q,hb,hl,hc,hn,hT,ht.eventually (eventually_ge_atTop (3*K)),
    ht.eventually (eventually_ge_atTop (3*((m:ℝ)+(n+1)))),
    ht.eventually (eventually_ge_atTop (3*((m:ℝ)+A₀+T/64+1)))]
    with i hi hb' hl' hc' hn' hT' hk hm' hm''
  rintro _ ⟨z,hz,rfl⟩
  by_cases hh : T ≤ |z.im|
  · exact Or.inl ⟨X i z-b,by simpa [mem_ball,dist_eq_norm] using hT' _ hz hh,
      by simp⟩
  right
  rw [eval (hl'.chart hc' hb'.disk) hz]
  obtain ⟨hhi,hlo⟩ := hn' _ hz
  have h₁ := abs_le.mp hlo
  apply witness (m := m) hi.room hi.clear hi.principal hs hb' hl' hz hhi
  · rw [add_re,add_re,one_re,natCast_re];linarith
  · rw [add_re,add_re,one_re,natCast_re];linarith
  · linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) m]
  · linarith
  linarith

end LeanLibrary.MarkedHorn
