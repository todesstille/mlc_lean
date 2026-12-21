module

public import LeanLibrary.ComplexDynamics.EscapePaths.SectionClock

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


structure PhysicalLoop (F : ℂ → ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (b : J → ℂ) (W : ℕ → J → ℂ → ℂ) (Y : ℂ → ℂ) (L : ℝ)
    (Tₙ : ℕ → ℂ × ℂ → ℂ) (B : ℕ → ℂ → ℂ) (f : J → ℂ) (C : ℕ → J → ℂ → ℂ) : Prop where
  cont : Continuous f
  inside : ∀ t, f t ∈ outlet L
  transient_at : ∀ t, Y (f t) ∈ transient F D
  origin : ∃ l, History F D (Y (f 0)) (target (b 0)) (l+1) ∧
    PreimageClock G Tₙ B W (f 0) (l+1) (tipOf C 0)

theorem ReturnTo.origin (h : ReturnTo 0 D G E H W l) (hd : LinkData F D G E b W q σ)
    (hc : PassageCharts F D Y U L A₀) (hV : ∀ t, f t ∈ outlet L) (hs : f 1 = f 0 + 1)
    (hp : NearPath 0 (Y ∘ f) H) :
    History F D (Y (f 0)) (target (b 0)) (l+1) := by
  obtain ⟨M,hm,hM,ht⟩ := h.before
  have hh : Tendsto (fun n : ℕ => (n,(0:ℂ))) atTop (nearby 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  have hu : History F D (Y (f 1)) (target (b 0)) l :=
    hd.family.history hM.isClosed hm tendsto_id tendsto_const_nhds
      ((hp.point 1).comp hh) (((hd.motion.near 0).point 0).comp hh)
      ((hh.eventually (ht.and h.hit)).mono fun _ hv => ⟨hv.1,hv.2⟩)
  have he := hc.start _ (hV 0) (hs ▸ hV 1)
  rw [← hs] at he
  refine ⟨?_,by rw [iterate_succ_apply,he];exact hu.value⟩
  rintro (_|i) hi
  · have hh' := hc.left (outlet_sub (hV 1) 1)
    simpa [hs] using hh'
  rw [iterate_succ_apply,he]
  exact hu.inside _ (by omega)

theorem ReturnTo.clock (h : ReturnTo 0 D G E H W l)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c)
    (hh : ∀ a, LocalLift a Tₙ f C (resample B H)) :
    PreimageClock G Tₙ B W (f 0) (l+1) (tipOf C 0) := by
  refine ⟨fun a => (hh a).path.point 0,?_⟩
  intro a
  have ht : Tendsto (fun p : ℕ × ℂ => (p.1,B p.1 p.2)) (nearby a) (nearby 0) :=
    tendsto_fst.prodMk (ho.parent a)
  filter_upwards [ht.eventually (h.step.and h.hit),(hh a).value] with p hp hv
  change (frozen G p.1 (B p.1 p.2))^[l+1] (Tₙ p.1 (p.2,C p.1 0 p.2)) = _
  rw [iterate_succ_apply,hv 0]
  have he : frozen G p.1 (B p.1 p.2) (resample B H p.1 0 p.2) = H p.1 1 (B p.1 p.2) :=
    hp.1.symm
  rw [he]
  exact hp.2


theorem PhysicalLoop.deep (h : PhysicalLoop F D G b W Y L Tₙ B f C)
    (hc : PassageCharts F D Y U L A₀) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ x : ℝ, 0 ≤ x →
      let z := loopClock f (-x) - i
      z ∈ outlet L ∧ z+1 ∈ outlet (L-1) ∧ ‖Y (z+1)‖ < ε ∧ Y (z+1) ∈ transient F D := by
  filter_upwards [hc.loop_left h.cont (-1) he,eventually_ge_atTop 2] with i hi hn x hx
  have hh := hi x hx
  dsimp only at hh ⊢
  rw [sub_neg_eq_add,add_sub_right_comm] at hh
  obtain ⟨t,n,hn',heq⟩ := loopClock_neg f hx 0 i
  simp only [sub_zero] at heq
  rw [heq] at hh ⊢
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2,by omega⟩
  have hu : f t - ↑(m+2:ℕ)+1 = f t - ↑(m+1:ℕ) := by push_cast;ring
  refine ⟨outlet_sub (h.inside t) _,?_,hh.2,?_⟩
  · rw [hu,Nat.cast_succ,← sub_sub]
    change (f t-↑m-1).re < L-1
    rw [sub_re,one_re]
    exact sub_lt_sub_right (show (f t-↑m).re < L from outlet_sub (h.inside t) m) _
  rw [hu]
  exact (hc.earlier (h.inside t) (show History F D (Y (f t)) (Y (f t)) 0 from
    ⟨by simp,rfl⟩) (m+1)).exterior (transient_back F D) (h.transient_at t)

end LeanLibrary.EscapePaths
