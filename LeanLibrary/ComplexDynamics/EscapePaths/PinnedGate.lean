module

public import LeanLibrary.ComplexDynamics.EscapePaths.InletUniqueness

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


theorem Gate.along (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (hφ : Tendsto φ atTop atTop) :
    Gate (Uₙ ∘ φ) (Wₙ ∘ φ) (Zₙ ∘ φ) (B ∘ φ) (Rₙ ∘ φ) (E ∘ φ) (E₁ ∘ φ) s v H₀ ρ L := by
  have ht (a : ℂ) : Tendsto (fun p : ℕ × ℂ => (φ p.1,p.2)) (nearby a) (nearby a) :=
    (hφ.comp tendsto_fst).prodMk tendsto_snd
  exact ⟨fun a => (h.phase a).comp (ht a),fun a => (ht a).eventually (h.hol a),
    fun a => (h.anchor a).comp (ht a),fun a => (ht a).eventually (h.window a)⟩

theorem Gate.pinned_exit (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (ht : ExitShift Uₙ Tₙ B₂ Rₙ K₀)
    (ho : MovingOutlet Y (outlet K₀) G E E₁ Tₙ B B₁ s c)
    (hc : PassageCharts F D Y U K₀ A₀) (hw : w ∈ outlet (K₀-1))
    (hu : Tendsto (fun n => atFlight Wₙ B₂ n (0,w)) atTop (𝓝 u)) :
    ∃ X, OutLog Y X Wₙ B₂ K₀ ρ L := by
  have hh : outlet (K₀-1) ⊆ outlet K₀ :=
    fun z hz => lt_trans (show z.re < K₀-1 from hz) (sub_one_lt K₀)
  have he := h.exit_flow ht ho
  have hi : Tendsto (fun n : ℕ => (n,(0:ℂ),w)) atTop (atTop ×ˢ 𝓝 ((0:ℂ),w)) :=
    tendsto_id.prodMk tendsto_const_nhds
  have hv : target u = Y w := tendsto_nhds_unique
    ((target_analytic u).continuousAt.tendsto.comp hu) (((he 0).projects _ hw).comp hi)
  obtain ⟨X,hX,hx⟩ := flow_log (outlet_open _) (convex_halfSpace_lt Complex.reLm.isLinear _)
    (hc.outgoing.mono hh) (fun _ hz => hc.avoids_zero hz) hw hv he
    (ProjectedFlow.pin he hw (hc.avoids_zero hw) hv hu)
  refine ⟨X,hX,?_,hx⟩
  intro z hz
  have hi' : Tendsto (fun n : ℕ => (n,(0:ℂ),z)) atTop (atTop ×ˢ 𝓝 ((0:ℂ),z)) :=
    tendsto_id.prodMk tendsto_const_nhds
  exact tilt_limit ((hx z hz 0).lim.comp hi') (h.exit_tilt ht z hz)

def PinnedGate (f : ℕ → Stage e.selection d) (ρ : ℝ) :=
  ∃ Wₙ Zₙ v L, Gate (fun n => (f n).attracting) Wₙ Zₙ
    (fun n => (f n).angle) (fun n => (f n).span)
    (fun n => (f n).parentExternal) (fun n => (f n).escapingSet)
    (f 0).direction v e.rise ρ L ∧
    ∃ w ∈ outlet (-e.loss-1), ∃ u,
      Tendsto (fun n => atFlight Wₙ (fun i => (f i).flight) n (0,w)) atTop (𝓝 u)

theorem PinnedGate.along (h : PinnedGate f₂ ρ) (hs : StageLimit f₂ g S)
    (hφ : Tendsto φ atTop atTop) : PinnedGate (f₂ ∘ φ) ρ := by
  obtain ⟨Wₙ,Zₙ,v,L,hg,w,hw,u,hu⟩ := h
  refine ⟨Wₙ ∘ φ,Zₙ ∘ φ,v,L,?_,w,hw,u,hu.comp hφ⟩
  simp only [comp_apply,hs.orientation]
  exact hg.along hφ

end LeanLibrary.EscapePaths
