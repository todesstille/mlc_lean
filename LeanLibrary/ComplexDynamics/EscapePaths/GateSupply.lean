module

public import LeanLibrary.ComplexDynamics.EscapePaths.GateAnchor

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


theorem StageLimit.gate (h : StageLimit f₂ g S) (hp : Slanted e ρ L)
    (hi : InletLimit f₂ U) (hu : U 1 ≠ 0) :
    ∃ Wₙ Zₙ v M, target v = U 1 ∧ Gate (fun n => (f₂ n).attracting) Wₙ Zₙ
      (fun n => (f₂ n).angle) (fun n => (f₂ n).span)
      (fun n => (f₂ n).parentExternal) (fun n => (f₂ n).escapingSet)
      (f₂ 0).direction v e.rise ρ M := by
  obtain ⟨X,T,Z,hx⟩ := hp.stages f₂
  have ha := Stage.angle_zero h.large
  have ht (a : ℂ) := (hi a 1 (by simp)).comp
    (show Tendsto (fun p : ℕ × ℂ => (p.1,p.2,(1:ℂ))) (nearby a) (atTop ×ˢ 𝓝 (a,1))
      from tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds))
  obtain ⟨A,r,he,hA⟩ := gated_pin (Xₙ := fun n => (f₂ n).inverseFatou)
    (B := fun n => (f₂ n).angle) hu ha (by
      intro a
      simpa only [comp_def,Stage.attracting,one_add_one_eq_two] using ht a)
  refine ⟨fun n => logClock (f₂ n).inverseFatou (T n) (T n) A,
    fun n => logClock (f₂ n).inverseFatou (T n) (Z n) A,_,tiltCost L r,he,
    ha,fun a => (Stage.angle_analytic h.large a).mono fun _ hv => hv.1,?_,?_⟩
  · intro a
    simpa only [logClock_pin] using (hA a).1
  intro a
  filter_upwards [Stage.eventually_room h.large a,Stage.eventually_steep h.large hp.pos a,
    (hA a).2] with p hr hs hm
  rw [← h.orientation p.1]
  exact Stage.window_logs hr.1 hr.2 (hx _ hr.1) hp hs hm.1 hm.2.1 hm.2.2

theorem OriginLimit.gate (h : OriginLimit f₅ g S) (hp : Slanted e ρ L)
    (hi : OriginInlet f₅ U) (hu : U 1 ≠ 0) :
    ∃ Wₙ Zₙ v M, target v = U 1 ∧ Gate (fun n => (f₅ n).attracting) Wₙ Zₙ
      (fun n => (f₅ n).angle) (fun n => (f₅ n).span)
      (fun n => (f₅ n).parentExternal) (fun n => (f₅ n).escapingSet)
      (f₅ 0).direction v e.rise ρ M := by
  obtain ⟨X,T,Z,hx⟩ := hp.origins f₅
  have ha := Origin.angle_zero h.large
  have ht (a : ℂ) := (hi a 1 (by simp)).comp
    (show Tendsto (fun p : ℕ × ℂ => (p.1,p.2,(1:ℂ))) (nearby a) (atTop ×ˢ 𝓝 (a,1))
      from tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds))
  obtain ⟨A,r,he,hA⟩ := gated_pin (Xₙ := fun n => (f₅ n).inverseFatou)
    (B := fun n => (f₅ n).angle) hu ha (by
      intro a
      simpa only [comp_def,Origin.attracting,one_add_one_eq_two] using ht a)
  refine ⟨fun n => logClock (f₅ n).inverseFatou (T n) (T n) A,
    fun n => logClock (f₅ n).inverseFatou (T n) (Z n) A,_,tiltCost L r,he,
    ha,fun a => (Origin.angle_analytic h.large a).mono fun _ hv => hv.1,?_,?_⟩
  · intro a
    simpa only [logClock_pin] using (hA a).1
  intro a
  filter_upwards [Origin.eventually_room h.large a,Origin.eventually_steep h.large hp.pos a,
    (hA a).2] with p hr hs hm
  rw [← h.orientation p.1]
  exact Origin.window_logs hr.1 hr.2 (hx _ hr.1) hp hs hm.1 hm.2.1 hm.2.2

end LeanLibrary.EscapePaths
