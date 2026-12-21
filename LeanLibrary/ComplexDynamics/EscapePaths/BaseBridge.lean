module

public import LeanLibrary.ComplexDynamics.EscapePaths.OutletBridge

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


theorem InvariantArc.non_escaping (h : InvariantArc F D q σ) :
    {z | runsAway F z} ⊆ (range q)ᶜ := by
  rintro _ he ⟨t,rfl⟩
  have hh (n : ℕ) : F^[n] (q t) ∈ range q := by
    induction n with
    | zero => exact mem_range_self t
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      rw [iterate_succ_apply',← hu,h.step]
      exact mem_range_self _
  obtain ⟨M,hm⟩ := (isCompact_range h.cont).isBounded.exists_norm_le
  obtain ⟨n,hn⟩ := ((show runsAway F (q t) from he).eventually (eventually_gt_atTop M)).exists
  exact hn.not_ge (hm _ (hh n))

theorem AbelPair.retreat_runs (h : AbelPair F D Y U L) (hw : w ∈ outlet L)
    (hr : runsAway F (Y w)) (i : ℕ) : runsAway F (Y (w-i)) := by
  apply (h.runs (w := w-i) (i := i) (by rwa [sub_add_cancel])).mp
  rwa [sub_add_cancel]

theorem PassageCharts.base_bridge (h : PassageCharts Q₀ D₀ Y U L A₀)
    (hu : u ∈ outlet L) (hw : w ∈ outlet L)
    (h₁ : runsAway Q₀ (Y u)) (h₂ : runsAway Q₀ (Y w)) :
    ∃ n : ℕ, ∃ f : J → ℂ, Continuous f ∧ (∀ t, f t ∈ outlet L ∧ runsAway Q₀ (Y (f t))) ∧
      f 0 = u-n ∧ f 1 = w-n := by
  obtain ⟨q,hq,_⟩ := base_arc
  have hc : Convex ℝ (outlet L) := convex_halfSpace_lt Complex.reLm.isLinear _
  obtain ⟨p,hp⟩ := (hc.isPathConnected ⟨_,hu⟩).joinedIn _ hu _ hw
  obtain ⟨n,hn⟩ := (h.clear hq (isCompact_range p.continuous) (range_subset_iff.mpr hp)).exists
  let f : J → ℂ := fun t => p t - ((n+1:ℕ):ℂ)
  have he (t : J) : f t ∈ outlet L := outlet_sub (hp t) _
  have hb (b : J → ℂ) (_ : Continuous b) (h' : target ∘ b = Y ∘ f) :
      JoinedIn baseLogExterior (b 0) (b 1) := by
    apply base_log_join
    · rw [show target (b 0) = Y (p 0 - ((n+1:ℕ):ℂ)) from congrFun h' 0,p.source]
      exact h.toAbelPair.retreat_runs hu h₁ _
    rw [show target (b 1) = Y (p 1 - ((n+1:ℕ):ℂ)) from congrFun h' 1,p.target]
    exact h.toAbelPair.retreat_runs hw h₂ _
  obtain ⟨m,P,hP⟩ := (h.bridge hq (p.continuous.sub continuous_const)
    he (fun t => hn _ (mem_range_self t)) hq.non_escaping
      (fun z _ hz => (runs_iff _ _ 1).mp hz) hb).exists
  refine ⟨n+1+m,P,P.continuous,hP,?_,?_⟩
  · rw [P.source]
    simp [sub_sub]
  rw [P.target]
  simp [sub_sub]

end LeanLibrary.EscapePaths
