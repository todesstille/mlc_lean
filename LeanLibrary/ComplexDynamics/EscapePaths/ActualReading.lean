module

public import LeanLibrary.ComplexDynamics.EscapePaths.OpenReading

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

local notation "J" => unitInterval

open LeanLibrary.MovingPhase
variable {V K : Set ℂ} {b q f : J → ℂ} {P T : J → ℂ → ℂ} {δ : ℝ}

variable {G : ℕ → ℂ × ℂ → ℂ} {B : ℕ → ℂ → ℂ} {C : ℕ → J → ℂ → ℂ}

variable {E : ℕ → ℂ → Set ℂ}

variable {X Y A : ℂ → ℂ} {m : ℕ → ℤ}

variable {W H : ℕ → J → ℂ → ℂ} {n : ℕ}


variable {C₁ C₂ : ℕ → J → ℂ → ℂ} {b₁ b₂ q₁ q₂ : J → ℂ} {η : ℝ}

variable {l N : ℕ} {uₙ : ℕ → J → ℂ}

variable {U : ℂ → ℂ} {M : Set ℂ}

variable {x y : ℕ → ℂ} {φ : ℕ → ℕ}

open LeanLibrary.SatelliteCrossing LeanLibrary.RotationSheets LeanLibrary.BlockWindow
variable {Pₙ : ℕ → ℂ → ℂ}

open LeanLibrary.RotationTree LeanLibrary.RationalSatelliteChains
open LeanLibrary.PhysicalDiskTower LeanLibrary.FixedCopyStart LeanLibrary.LiftedFamily
variable {d : ℕ} {L : ℝ}

open LeanLibrary.ExteriorCylinder LeanLibrary.ExteriorTower LeanLibrary.LocalExteriorLift
open LeanLibrary.FamilyReturn LeanLibrary.SignedFamily LeanLibrary.DigitReturn
open LeanLibrary.RotationInverse LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.PetalExtension
open LeanLibrary.RotationOutlet LeanLibrary.LocatedReturn LeanLibrary.SignedOrbit
open LeanLibrary.SatelliteTower
variable {t z : ℂ} {m₀ : ℤ}

open LeanLibrary.CriticalInverse LeanLibrary.InouShishikura
variable {o : Selection} {u₀ : Stage o d} {f₀ : ℕ → Stage o d}

open LeanLibrary.OutgoingPassage LeanLibrary.OutgoingRigidity LeanLibrary.QuantitativeInverse
variable {b₀ Z₀ Y₀ : ℂ → ℂ} {H₀ C₀ K₀ : ℝ} {j₀ : ℕ} {a₀ : ℕ → ℂ}

variable {e : Calibration} {k₀ : ℕ}

open LeanLibrary.AnalyticMotion
variable {P₀ U₀ : ℕ → ℂ → ℂ} {M₀ : ℕ → ℝ} {S₀ : ℕ → Set ℂ}


local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)
variable {s : ℂ} {p₀ : Stage o (d+1)} {f₁ : ℕ → Stage o (d+1)}
open LeanLibrary.SectorReflection
open scoped ComplexConjugate

variable {f₂ : ℕ → Stage e.selection d} {g₂ : ℂ → ℂ} {S₂ : Set ℂ}

variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}


structure ReadingMotion (f : ℕ → Stage o d) (G : ℕ → ℂ × ℂ → ℂ)
    (F : ℂ → ℂ) (D : Set ℂ) (Y U : ℂ → ℂ) (c : ℂ) : Prop where
  point : ∀ a v p, recorded F D Y U (-o.loss) (f 0).direction c v p →
    Flow (a,v) (extended f G) (turn a * p) ∧
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 (a,v), q.2.2 ∈ (f q.1).escapingSet q.2.1 ↔
      extended f G q.1 q.2 ∈ (f q.1).escapingSet q.2.1

theorem ReadingMotion.single (h : ReadingMotion f₀ G F D Y U c)
    (hv : recorded F D Y U (-o.loss) (f₀ 0).direction c v p) :
    readMap F D Y U (-o.loss) (f₀ 0).direction c v = p := by
  have he := recorded.spec (show v ∈ readDomain F D Y U (-o.loss) (f₀ 0).direction c from ⟨_,hv⟩)
  simpa only [turn_jet.2.1,one_mul] using
    tendsto_nhds_unique (h.point 0 _ _ he).1.lim (h.point 0 _ _ hv).1.lim

theorem ReadingMotion.maps (h : ReadingMotion f₀ G F D Y U c) :
    let V := readDomain F D Y U (-o.loss) (f₀ 0).direction c
    let H := readMap F D Y U (-o.loss) (f₀ 0).direction c
    Family H V (extended f₀ G) ∧ Reads H V (extended f₀ G) (fun n => (f₀ n).escapingSet) := by
  exact ⟨⟨fun a _ hv => (h.point a _ _ (recorded.spec hv)).1.hol,
    fun a _ hv => (h.point a _ _ (recorded.spec hv)).1.lim⟩,
    fun a _ hv _ _ => (h.point a _ _ (recorded.spec hv)).2⟩

variable {f₃ : ℕ → Stage e.selection (d+1)}

/-- On the full set of finite readings, both analytic convergence
and the escape equivalence hold on the same family, for either sign. -/
theorem Parent.actual_reading (h : ∀ n, Parent (f₂ n) (f₃ n))
    (hp : StageLimit f₂ g S) (hc : StageLimit f₃ g₂ S₂)
    (hs : Sheet F D) (hd : DisksAt F D 1) (hg : Family F D G) (he : Matches f₂ G)
    (hr : Reads F D G (fun n => (f₂ n).escapingSet)) (hoff : OffsetLimit f₃ c) :
    ∃ Y U, Repeller g Y (1-e.loss) ∧ MarkedStrip.Parametrization g U ∧
      OutSector F (outValue Y) (outlet (-e.loss)) (normalizedCoeff g) ∧
      MovingOutlet (outValue Y) (outlet (-e.loss)) G (fun n => (f₂ n).escapingSet)
        (fun n => (f₃ n).escapingSet) (fun n => (f₃ n).repelling) (fun n => (f₃ n).angle)
        (fun n => (f₃ n).offset) (f₃ 0).direction c ∧
      ReadingMotion f₃ G F D (outValue Y) (outValue U) c := by
  obtain ⟨Y,hy,hout,hm⟩ := Parent.actual_outlet h hp hc hs hd hg he hoff
  obtain ⟨U,hu,hi⟩ := hc.inlet (Parent.germ h hp) hp.based
  have ht : OutletLimit f₃ (outValue Y) := fun a => (hm.chart a).limit
  rw [← (show (fun n => (f₃ n).parentExternal) = (fun n => (f₂ n).escapingSet)
    from funext fun n => (h n).escape)] at hr
  exact ⟨Y,U,hy,hu,hout,hm,⟨fun a _ _ hv =>
    hc.read_point hoff ht hi hu hs.fixed (hg.at_root turn_jet.2.1) hr a
      (Parent.fits h hp hc hs hd hg he a) hv⟩⟩

end LeanLibrary.EscapePaths
