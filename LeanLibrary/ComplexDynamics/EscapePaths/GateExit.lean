module

public import LeanLibrary.ComplexDynamics.EscapePaths.ExitShift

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


theorem Gate.exit_eq (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (ht : ExitShift Uₙ Tₙ B₂ Rₙ K₀) (hw : w ∈ outlet K₀) (a : ℂ) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w),
      AnalyticAt ℂ (atFlight Wₙ B₂ p.1) p.2 ∧
      turn (B p.1 p.2.1)*target (atFlight Wₙ B₂ p.1 p.2) = Tₙ p.1 p.2 ∧
      |(atFlight Wₙ B₂ p.1 p.2).re| ≤ L + 4*ρ*|(atFlight Wₙ B₂ p.1 p.2).im| := by
  have hh : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,w)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  filter_upwards [hh.eventually (h.window a),hh.eventually (ht.hol a),ht.window hw a]
    with p hp ha hz
  have he := hp.target_eq _ hz
  refine ⟨?_,by rw [← ht.end_eq]; exact he,hp.tilt _ hz⟩
  exact (hp.panel _ hz).comp (f := fun q : ℂ × ℂ => (q.1,q.2+B₂ p.1 q.1))
    (analyticAt_fst.prod (analyticAt_snd.fun_add (ha.comp analyticAt_fst)))

theorem Gate.exit_flow (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (ht : ExitShift Uₙ Tₙ B₂ Rₙ K₀)
    (ho : MovingOutlet Y (outlet K₀) G E E₁ Tₙ B B₁ s c)
    (a : ℂ) : ProjectedFlow (atFlight Wₙ B₂) (outlet (K₀-1)) Y a := by
  have hsub : outlet (K₀-1) ⊆ outlet K₀ := fun z hz => lt_trans (show z.re < K₀-1 from hz) (sub_one_lt K₀)
  refine ⟨fun z hz => (h.exit_eq ht (hsub hz) a).mono fun _ hp => hp.1,fun z hz => ?_⟩
  have hh := (Flow.cast (h.phase a) (h.hol a) z).lim
  have hb := ((ho.chart a).limit _ (hsub hz)).div
    ((turn_jet.1 0 (mem_univ _)).continuousAt.tendsto.comp hh)
    (show turn 0 ≠ 0 from Complex.exp_ne_zero _)
  rw [turn_jet.2.1,div_one] at hb
  refine hb.congr' ?_
  filter_upwards [h.exit_eq ht (hsub hz) a] with p hp
  exact (div_eq_iff (show turn (B p.1 p.2.1) ≠ 0 from Complex.exp_ne_zero _)).mpr
    (hp.2.1.symm.trans (mul_comm ..))

theorem Gate.exit_tilt (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (ht : ExitShift Uₙ Tₙ B₂ Rₙ K₀) :
    HoldsTilt (atFlight Wₙ B₂) (outlet (K₀-1)) ρ L := by
  intro z hz
  have hh : Tendsto (fun n : ℕ => (n,(0:ℂ),z)) atTop (atTop ×ˢ 𝓝 ((0:ℂ),z)) :=
    tendsto_id.prodMk tendsto_const_nhds
  exact (hh.eventually (h.exit_eq ht (lt_trans hz (sub_one_lt K₀)) 0)).mono fun _ hp => hp.2.2


structure OutLog (Y X : ℂ → ℂ) (Wₙ : ℕ → ℂ × ℂ → ℂ)
    (B₂ : ℕ → ℂ → ℂ) (K₀ ρ L : ℝ) : Prop where
  fixed : FixedLog Y X (outlet (K₀-1))
  tilt : Tilted X (outlet (K₀-1)) ρ L
  flow : ∀ w ∈ outlet (K₀-1), ∀ a, Flow (a,w) (atFlight Wₙ B₂) (X w)

theorem Gate.outgoing (h : Gate Uₙ Wₙ Zₙ B Rₙ E E₁ s v H₀ ρ L)
    (ht : ExitShift Uₙ Tₙ B₂ Rₙ K₀)
    (ho : MovingOutlet Y (outlet K₀) G E E₁ Tₙ B B₁ s c)
    (hc : PassageCharts F D Y U K₀ A₀) (hp : 0 < ρ) :
    ∃ φ X, StrictMono (φ : ℕ → ℕ) ∧ OutLog Y X (Wₙ ∘ φ) (B₂ ∘ φ) K₀ ρ L := by
  have hw : ((↑(K₀-1-1) : ℂ)) ∈ outlet (K₀-1) := by
    change (↑(K₀-1-1) : ℂ).re < K₀-1
    rw [ofReal_re]
    exact sub_one_lt _
  have hh : outlet (K₀-1) ⊆ outlet K₀ :=
    fun z hz => lt_trans (show z.re < K₀-1 from hz) (sub_one_lt K₀)
  obtain ⟨φ,X,hφ,hX,hx,hf⟩ := (h.exit_tilt ht).select hp (h.exit_flow ht ho)
    (outlet_open _) (convex_halfSpace_lt Complex.reLm.isLinear _)
    (hc.outgoing.mono hh) (fun _ hz => hc.avoids_zero hz) hw
  exact ⟨φ,X,hφ,hX,hx,hf⟩

end LeanLibrary.EscapePaths
