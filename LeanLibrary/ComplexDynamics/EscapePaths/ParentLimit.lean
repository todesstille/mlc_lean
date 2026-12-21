module

public import LeanLibrary.ComplexDynamics.EscapePaths.StageParent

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

local notation "nearby" => fun a : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 a)

variable {s : ℂ}

open LeanLibrary.OutgoingRigidity LeanLibrary.SignedFatouSheet

variable {p₀ : Stage o (d+1)} {f₁ : ℕ → Stage o (d+1)}


theorem StageLimit.parents (h : StageLimit f₁ g S) (hd : 0 < d) :
    ∃ (φ : ℕ → ℕ) (f : ℕ → Stage o d) (g₀ : ℂ → ℂ) (S₀ : Set ℂ),
      StrictMono φ ∧ (∀ n, Parent (f n) (f₁ (φ n))) ∧ StageLimit f g₀ S₀ := by
  choose f hf using fun n => (f₁ n).parent hd
  have hh : Divergent (fun n => (f n).toFrame) := by
    intro i hi
    have hu := h.large i (hi.trans (Nat.le_succ _))
    exact hu.congr' (Eventually.of_forall fun n => by rw [← (hf n).word])
  obtain ⟨φ,g₀,S₀,hφ,hb,hm,hl⟩ := Stage.local_limit (f₀ := f) hh
  refine ⟨φ,f ∘ φ,g₀,S₀,hφ,fun _ => hf _,hh.along hφ.tendsto_atTop,?_,hb,hm,hl⟩
  intro n i hi
  simp only [comp_apply,(hf _).word]
  exact (h.signs _ i (hi.trans (Nat.le_succ _))).trans (h.signs _ i (hi.trans (Nat.le_succ _))).symm

theorem Parent.motion {g₁ : ℂ → ℂ} {S₁ : Set ℂ}
    (h : ∀ n, Parent (f₀ n) (f₁ n)) (hp : StageLimit f₀ g S) (hc : StageLimit f₁ g₁ S₁)
    (hs : Sheet F D) (hd : DisksAt F D 1) (hg : Family F D G) (he : Matches f₀ G)
    (hoff : OffsetLimit f₁ c)
    (hu : AnalyticOnNhd ℂ U (outlet (-o.loss))) (hi : InjOn U (outlet (-o.loss)))
    (hb : ∀ w ∈ outlet (-o.loss), ‖U w‖ ≤ 27/10)
    (ht : OutletLimit f₁ U) :
    MovingOutlet U (outlet (-o.loss)) G (fun n => (f₀ n).escapingSet)
      (fun n => (f₁ n).escapingSet) (fun n => (f₁ n).repelling) (fun n => (f₁ n).angle)
      (fun n => (f₁ n).offset) (f₁ 0).direction c := by
  have ho : IsOpen (outlet (-o.loss)) := isOpen_lt continuous_re continuous_const
  rw [← (show (fun n => (f₁ n).parentExternal) = (fun n => (f₀ n).escapingSet)
    from funext fun n => (h n).escape)]
  refine hc.outlet_motion hoff ho hu hi ht ?_
  intro w hw
  filter_upwards [hp.agree_near hs hd hg he 0 (mem_ball_zero_iff.mpr
    (lt_of_le_of_lt (hb w hw) (by norm_num : (27:ℝ)/10 < 27/8)))] with p hx
  rwa [(h p.1).map]

end LeanLibrary.EscapePaths
