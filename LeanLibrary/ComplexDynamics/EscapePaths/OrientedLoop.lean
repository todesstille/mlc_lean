module

public import LeanLibrary.ComplexDynamics.EscapePaths.EdgeLift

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

variable {f₃ : ℕ → Stage e.selection (d+1)} {σ : J → J} {A₀ : ℂ}

open LeanLibrary.ProperInverseDisk
local notation "Q₀" => normalizeValue Qzero
local notation "D₀" => ({(4:ℂ)}ᶜ : Set ℂ)

open LeanLibrary.SignedFatouSheet
variable {u₁ : Origin o} {f₄ : ℕ → Origin o}
variable {u₂ : Origin e.selection} {f₅ : ℕ → Origin e.selection}
variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}

variable {E₁ : ℕ → ℂ → Set ℂ} {B₁ : ℕ → ℂ → ℂ} {Tₙ : ℕ → ℂ × ℂ → ℂ}
variable {Z : ℂ → ℂ} {η₀ : ℂ} {m₁ : ℤ}

variable {Rₙ : ℕ → ℂ → ℝ} {Uₙ Vₙ : ℕ → ℂ × ℂ → ℂ}
variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Dₙ : ℕ → ℕ} {l₀ : ℤ} {x₀ : ℝ} {M₁ : ℕ → ℤ}

open LeanLibrary.ConicalChart
variable {ρ κ₀ : ℝ} {Λ : ℂ → ℂ}

open LeanLibrary.OrbitComparison LeanLibrary.LocalShift
open LeanLibrary.ConicalTravel LeanLibrary.ChildLift
open LeanLibrary.ReflectedChild
variable {X₀ : ℂ → ℂ}

open LeanLibrary.PhysicalFlight LeanLibrary.FixedPointSplitting
variable {F₀ U₁ X₁ Λ₁ Z₁ : ℂ → ℂ → ℂ} {Ω : ℂ → Set ℂ} {R₁ : ℂ → ℝ}
variable {P₂ P₃ : ℂ × ℂ → ℂ}

variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Λₙ : ℕ → ℂ × ℂ → ℂ} {Xₙ : ℕ → ℂ → ℂ → ℂ}

variable {M₂ : ℝ} {S₁ : Set ℂ}

local notation "east" => Filter.comap Complex.re atTop

variable {B₂ : ℕ → ℂ → ℂ}

variable {B₃ : ℕ → ℂ → ℂ}


structure OrientedLoop (F : ℂ → ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (b : J → ℂ) (W : ℕ → J → ℂ → ℂ) (Y : ℂ → ℂ) (L : ℝ)
    (Tₙ : ℕ → ℂ × ℂ → ℂ) (B B₁ : ℕ → ℂ → ℂ) (s c : ℂ)
    (f : J → ℂ) (C : ℕ → J → ℂ → ℂ) (b₁ : J → ℂ) (C₁ : ℕ → J → ℂ → ℂ) : Prop
    extends PhysicalLoop F D G b W Y L Tₙ B f C where
  positive : s = 1 → b₁ = plusPath f c ∧ C₁ = plusMotion C B₁
  negative : s = -1 → b₁ = minusPath f c ∧ C₁ = minusMotion C B₁

theorem LinkData.orient (hd : LinkData F D G E b W q σ)
    (hc : PassageCharts F D Y U L A₀) (hG : Family F D G)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c)
    (hj : Rejects F D Y (outlet L) K s c)
    (hi : Injective q) (hn : deriv F 0 ≠ 0) :
    ∃ b₁ C₁, BoundaryLoop K b₁ ∧ LogMotion E₁ b₁ C₁ ∧
      ∃ f C, OrientedLoop F D G b W Y L Tₙ B B₁ s c f C b₁ C₁ := by
  obtain ⟨f,H,l,hf,hf₁,hs,hp,hR⟩ := hd.arc.path_from_attachments hi hd.sheet hc.drift hn
    hd.boundary hG hd.reads hd.motion hd.meets hd.attached ho.op ho.analytic ho.inj hc.sector
  obtain ⟨C,hC,h₁,h₂⟩ := ho.up hf (fun t => (hf₁ t).1) hs hp hR
  have hh : PhysicalLoop F D G b W Y L Tₙ B f C :=
    ⟨hf,fun t => (hf₁ t).1,fun t => (hf₁ t).2,l,hR.origin hd hc (fun t => (hf₁ t).1) hs hp,
      hR.clock ho hC⟩
  have hm (t : J) := hj _ (hf₁ t).1 (hf₁ t).2
  rcases ho.sign with rfl|rfl
  · have H' := fun a => (hC a).path.offset (ho.offset a) (ho.shift a)
    have h₀ : f 1+c = f 0+c+1 := by rw [hs];ring
    refine ⟨plusPath f c,plusMotion C B₁,⟨(H' 0).cont,h₀,?_⟩,
      ⟨H',h₀,?_,?_⟩,f,C,hh,fun _ => ⟨rfl,rfl⟩,by norm_num⟩
    · simpa only [one_mul,plusPath] using hm
    · intro a
      filter_upwards [h₁ a] with p hu
      simp only [plusMotion,hu];ring
    simpa only [one_mul,plusMotion] using h₂
  have H' := fun a => (hC a).path.opposite.offset (ho.offset a) (ho.shift a)
  have h₀ : minusPath f c 1 = minusPath f c 0 + 1 := by
    simp only [minusPath,unitInterval.symm_zero,unitInterval.symm_one,hs];ring
  refine ⟨minusPath f c,minusMotion C B₁,⟨(H' 0).cont,h₀,?_⟩,
    ⟨H',h₀,?_,?_⟩,f,C,hh,by norm_num,fun _ => ⟨rfl,rfl⟩⟩
  · intro t
    simpa only [neg_one_mul,minusPath] using hm (unitInterval.symm t)
  · intro a
    filter_upwards [h₁ a] with p hu
    simp only [minusMotion,unitInterval.symm_zero,unitInterval.symm_one,hu];ring
  intro a
  filter_upwards [h₂ a] with p hu t
  simpa only [neg_one_mul,minusMotion] using hu (unitInterval.symm t)

end LeanLibrary.EscapePaths
