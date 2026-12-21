module

public import LeanLibrary.ComplexDynamics.EscapePaths.OutletRetreat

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

theorem RegularCover.agree_on_path {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    {l x y : T → ℂ} {t₀ : T} (s : RegularCover F D) (hx : Continuous x) (hy : Continuous y)
    (dx : ∀ t, x t ∈ D) (dy : ∀ t, y t ∈ D) (hl : ∀ t, l t ∈ regular_values)
    (ex : ∀ t, F (x t) = l t) (ey : ∀ t, F (y t) = l t) (ha : x t₀ = y t₀) :
    x = y := by
  let A := D.indicator F
  have h₁ (t : T) : A (x t) = l t := (indicator_of_mem (dx t) F).trans (ex t)
  have h₂ (t : T) : A (y t) = l t := (indicator_of_mem (dy t) F).trans (ey t)
  have hX (t : T) : x t ∈ A ⁻¹' regular_values :=
    show A (x t) ∈ regular_values from (h₁ t).symm ▸ hl t
  have hY (t : T) : y t ∈ A ⁻¹' regular_values :=
    show A (y t) ∈ regular_values from (h₂ t).symm ▸ hl t
  have H := (s.cover.isCoveringMap_restrictPreimage regular_values).eq_of_comp_eq
    (hx.subtype_mk hX) (hy.subtype_mk hY)
    (funext fun t => Subtype.ext ((h₁ t).trans (h₂ t).symm)) t₀ (Subtype.ext ha)
  exact funext fun t => congrArg Subtype.val (congrFun H t)

theorem PassageCharts.clock_lift (h : PassageCharts F D Y U L A₀)
    (hi : InvariantArc F D q σ) (hf : Continuous f) (hV : ∀ t, f t ∈ outlet L)
    (hk : ∀ t, Y (f t) ∉ range q) :
    ∃ b gₙ, Continuous b ∧ target ∘ b = Y ∘ f ∧
      Branches F D (range q)ᶜ (outer (range q) (b 0)) target gₙ ∧
        ∀ n t, gₙ n (b t) = Y (f t-n) := by
  have hn (t) := (hi.cut.complement (hk t)).1
  obtain ⟨A,R,ha⟩ := local_log (hn 0)
  have he : turn (-A (Y (f 0))) = Y (f 0) := ha.right _ (mem_closedBall_self ha.pos.le)
  obtain ⟨l,hl,_,he'⟩ := phase_path (h.outgoing.continuousOn.comp_continuous hf hV) hn he
  let b := fun t => -l t
  have hb : Continuous b := hl.neg
  have hz (t) : target (b t) = Y (f t) := by simp [target,b,he']
  have hu (t) : target (b t) ∉ range q := (hz t).symm ▸ hk t
  have hm := hi.cut.log_path hb rfl hu
  obtain ⟨gₙ,hg,ha',_⟩ := (h.backward (hV 0)).log_tower h.cover hi.cut hi.exterior.back
    (hu 0) (by simpa using hz 0)
  refine ⟨b,gₙ,hb,funext hz,hg,?_⟩
  intro n
  induction n with
  | zero => simpa [hg.start] using hz
  | succ n ih =>
    have hy : Continuous (fun t => Y (f t-((n+1:ℕ):ℂ))) :=
      h.outgoing.continuousOn.comp_continuous (hf.sub continuous_const)
        (fun t => outlet_sub (hV t) _)
    have hc := h.cover.agree_on_path ((hg.analytic _).continuousOn.comp_continuous hb hm)
      hy (fun t => hg.inside n (hm t)) (fun t => h.left (outlet_sub (hV t) _))
      (fun t => hi.cut.complement (hg.avoids n (hm t))) (fun t => hg.step n _ (hm t))
      (fun t => ((h.backward (hV t)).step n).trans (ih t).symm) (t₀ := 0) (ha' _)
    exact congrFun hc

end LeanLibrary.EscapePaths
