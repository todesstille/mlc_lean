module

public import LeanLibrary.ComplexDynamics.EscapePaths.LinkMotion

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


def rephase (G : ℕ → ℂ × ℂ → ℂ) (B : ℕ → ℂ → ℂ) (n : ℕ) (p : ℂ × ℂ) :=
  G n (B n p.1,p.2)

theorem RootFamily.rephase_at (h : RootFamily 0 F D G)
    (ht : Tendsto (uncurry B) (nearby a) (𝓝 0))
    (ha : ∀ᶠ p in nearby a, AnalyticAt ℂ (B p.1) p.2) :
    RootFamily a F D (rephase G B) := by
  have hh (z : ℂ) : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,z)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have he (z : ℂ) : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,B p.1 p.2.1,p.2.2))
      (atTop ×ˢ 𝓝 (a,z)) (atTop ×ˢ 𝓝 ((0:ℂ),z)) :=
    tendsto_fst.prodMk ((ht.comp (hh z)).prodMk_nhds (continuousAt_snd.tendsto.comp tendsto_snd))
  refine ⟨fun z hz => ?_,fun z hz => (h.limit _ hz).comp (he z)⟩
  filter_upwards [(he z).eventually (h.analytic _ hz),(hh z).eventually ha] with p hp hv
  exact hp.comp (f := fun q : ℂ × ℂ => (B p.1 q.1,q.2))
    ((hv.comp analyticAt_fst).prod analyticAt_snd)

def alongClock (Tₙ : ℕ → ℂ × ℂ → ℂ) (B₂ : ℕ → ℂ → ℂ) :=
  fun n z => Tₙ n (z,B₂ n z)

/-- A moving clock for a preimage of a fixed parent path endpoint. -/
structure PreimageClock (G Tₙ : ℕ → ℂ × ℂ → ℂ) (B : ℕ → ℂ → ℂ)
    (W : ℕ → J → ℂ → ℂ) (w : ℂ) (k : ℕ) (B₂ : ℕ → ℂ → ℂ) : Prop where
  lim : ∀ a, Tendsto (uncurry B₂) (nearby a) (𝓝 w)
  hit : ∀ a, ∀ᶠ p in nearby a, (frozen G p.1 (B p.1 p.2))^[k] (Tₙ p.1 (p.2,B₂ p.1 p.2)) =
    W p.1 0 (B p.1 p.2)

def leftBy (B₂ : ℕ → ℂ → ℂ) (n : ℕ) := fun i z => B₂ i z - n

theorem PreimageClock.retreat (h : PreimageClock G Tₙ B W w k B₂)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c) (hw : w ∈ outlet L)
    (n : ℕ) : PreimageClock G Tₙ B W (w-n) (k+n) (leftBy B₂ n) := by
  have hh (n : ℕ) (a : ℂ) : Tendsto (uncurry (leftBy B₂ n)) (nearby a) (𝓝 (w-n)) :=
    (h.lim a).sub_const _
  refine ⟨hh _,?_⟩
  intro a
  induction n with
  | zero => simpa [leftBy] using h.hit a
  | succ n ih =>
    have ht := tendsto_fst.prodMk (tendsto_snd.prodMk_nhds (hh (n+1) a))
    have he (z : ℂ) : z-↑(n+1:ℕ)+1 = z-n := by push_cast;ring
    filter_upwards [ih,ht.eventually (ho.abel a _ (outlet_sub hw (n+1))
      ((he w).symm ▸ outlet_sub hw n))] with p hp hv
    change Tₙ p.1 (p.2,B₂ p.1 p.2-↑(n+1:ℕ)+1) =
      frozen G p.1 (B p.1 p.2) (Tₙ p.1 (p.2,leftBy B₂ (n+1) p.1 p.2)) at hv
    rw [he] at hv
    rw [Nat.add_succ k n,iterate_succ_apply,← hv]
    exact hp


theorem PreimageClock.identify {x : ℕ → ℂ → ℂ} (h : PreimageClock G Tₙ B W w k B₂)
    (ho : MovingOutlet Y (outlet L) G E E₁ Tₙ B B₁ s c)
    (hd : LinkData F D G E b W q σ) (hm : History F D (Y w) (target (b 0)) k)
    (hr : RealHistory 0 G (Y w) k x (tipOf W 0))
    (hf : ∀ a, LocalLift a Tₙ f C (resample B H))
    {t₀ : J} (hw : w ∈ outlet L) (he : f t₀ = w) (hx : tipOf H t₀ = x)
    (a : ℂ) : ∀ᶠ p in nearby a, B₂ p.1 p.2 = C p.1 t₀ p.2 := by
  have ht := tendsto_fst.prodMk (tendsto_snd.prodMk_nhds (h.lim a))
  have hs : Tendsto (fun p : ℕ × ℂ => (p.1,B p.1 p.2)) (nearby a) (nearby 0) :=
    tendsto_fst.prodMk (ho.parent a)
  have hh : RealHistory a (rephase G B) (Y w) k (alongClock Tₙ B₂) (tipOf (resample B W) 0) :=
    ⟨((ho.chart a).limit _ hw).comp ht,h.hit a⟩
  have hh' : RealHistory a (rephase G B) (Y w) k (tipOf (resample B H) t₀)
      (tipOf (resample B W) 0) := by
    subst x
    exact ⟨hr.limit.comp hs,hs.eventually hr.hit⟩
  have heq := hh.unique hh' hm hd.sheet (transient_back F D) hd.regular
    (hd.family.rephase_at (ho.parent a) (ho.hol a))
    ((transient_back F D).beyond (hd.boundary.outside 0))
    ((hd.motion.near 0).substitute (ho.parent a) (ho.hol a))
  obtain ⟨ε,hε,hu⟩ := (hf a).only
  filter_upwards [hu,heq,(h.lim a).eventually (closedBall_mem_nhds _ hε)] with p hp hv hz
  exact hp t₀ _ (by rw [he];exact hz) hv

end LeanLibrary.EscapePaths
