module

public import LeanLibrary.ComplexDynamics.EscapePaths.InletReturn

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


/-- Joint analytic convergence at a specified phase and input. -/
structure Flow (ξ : ℂ × ℂ) (Y : ℕ → ℂ × ℂ → ℂ) (v : ℂ) : Prop where
  hol : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 ξ, AnalyticAt ℂ (Y p.1) p.2
  lim : Tendsto (uncurry Y) (atTop ×ˢ 𝓝 ξ) (𝓝 v)

def flowSteps (G B : ℕ → ℂ × ℂ → ℂ) (k : ℕ) (Y : ℕ → ℂ × ℂ → ℂ)
    (n : ℕ) (q : ℂ × ℂ) := (frozen G n (B n q))^[k] (Y n q)

theorem Flow.pair (h : Flow ξ Yₙ v) (hw : Flow ξ Wₙ w) :
    Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,Yₙ p.1 p.2,Wₙ p.1 p.2))
      (atTop ×ˢ 𝓝 ξ) (atTop ×ˢ 𝓝 (v,w)) :=
  tendsto_fst.prodMk (h.lim.prodMk_nhds hw.lim)

theorem Flow.apply (h : Flow ξ Yₙ v) (hw : Flow ξ Wₙ w)
    (hg : Flow (v,w) G p) :
    Flow ξ (fun n q => G n (Yₙ n q,Wₙ n q)) p := by
  refine ⟨?_,hg.lim.comp (h.pair hw)⟩
  filter_upwards [h.hol,hw.hol,(h.pair hw).eventually hg.hol] with q hy hx hh
  exact hh.comp (f := fun z => (Yₙ q.1 z,Wₙ q.1 z)) (hy.prod hx)

theorem phase_flow (t z : ℂ) : Flow (t,z) (fun _ => Prod.fst) t :=
  ⟨Eventually.of_forall fun _ => analyticAt_fst,continuousAt_fst.tendsto.comp tendsto_snd⟩

theorem Flow.cast (h : Tendsto (uncurry B) (nearby t) (𝓝 a))
    (ha : ∀ᶠ q in nearby t, AnalyticAt ℂ (B q.1) q.2) (z : ℂ) :
    Flow (t,z) (fun n q => B n q.1) a := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1)) (atTop ×ˢ 𝓝 (t,z)) (nearby t) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  refine ⟨?_,h.comp ht⟩
  filter_upwards [ht.eventually ha] with q hq using hq.comp (f := Prod.fst) analyticAt_fst

theorem History.flow (h : History F D v p k) (s : F 0 = 0)
    (hg : RootFamily 0 F D G) (hr : Reads F D G E) (hn : p ≠ 0)
    (ht : Flow ξ Zₙ 0) (hy : Flow ξ Yₙ v) :
    Flow ξ (flowSteps G Zₙ k Yₙ) p ∧
    ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 ξ,
      Yₙ q.1 q.2 ∈ E q.1 (Zₙ q.1 q.2) ↔ flowSteps G Zₙ k Yₙ q.1 q.2 ∈ E q.1 (Zₙ q.1 q.2) := by
  induction k generalizing v Yₙ with
  | zero =>
    have hv : v = p := h.value
    exact ⟨hv ▸ hy,Eventually.of_forall fun _ => Iff.rfl⟩
  | succ k ih =>
    have hf : F v ≠ 0 := by
      intro he
      apply hn
      rw [← h.drop.value,he]
      exact Function.iterate_fixed s _
    have hu := ht.apply hy (show Flow (0,v) G (F v) from
      ⟨hg.analytic _ h.start,hg.limit _ h.start⟩)
    obtain ⟨hh,hj⟩ := ih h.drop hu
    have hc := (ht.pair hy).eventually (hr 0 _ h.start (fun he => hf (he.symm ▸ s)) hf)
    simp only [flowSteps,iterate_succ_apply,frozen] at hh hj ⊢
    exact ⟨hh,(hc.and hj).mono fun _ he => he.1.trans he.2⟩

end LeanLibrary.EscapePaths
