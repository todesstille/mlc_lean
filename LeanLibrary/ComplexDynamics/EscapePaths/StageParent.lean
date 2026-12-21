module

public import LeanLibrary.ComplexDynamics.EscapePaths.StageHistory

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


/-- The parent of an actual stage is an actual stage, with the same
map, domains, and external set that were used to build the child. -/
structure Parent (f : Stage o d) (p : Stage o (d+1)) : Prop where
  word : f.ang = p.ang
  family : p.family = f.baseMap
  domain : p.domain = f.patch
  external : p.external = f.externalSet
  phase : p.coordinate = f.phase

theorem Stage.parent (p : Stage o (d+1)) (hd : 0 < d) :
    ∃ f : Stage o d, Parent f p := by
  have hw : Blocks o.threshold p.ang (units p.ang) d :=
    signed_blocks p.ang (fun i hi => p.signed i (by omega)) (fun i hi => p.early i (by omega))
  obtain ⟨U,hu,hp⟩ := tower o.valid p.chain hw
  have he := hp d le_rfl
  rw [Presented,ite_eq_right hd.ne'] at he
  obtain ⟨F,Ω,α,D,h,hU⟩ := he
  have H := hu.charts d le_rfl
  let f : Stage o d := ⟨⟨p.ang,p.domains,p.roots,p.chain,fun i hi => p.signed i (by omega),
    U d,H.node,H.bounds⟩,F,Ω,α,D,h,hU⟩
  have hg := p.generated
  rw [unit_history,ite_eq_right hd.ne'] at hg
  have hl := generated_large p.generated d (Nat.lt_succ_self _)
  have heq : parameter f.family o.radius (-1) f.digit = f.angle := by
    funext z
    rw [parameter,ite_eq_right (by norm_num : (-1:ℂ) ≠ 1)]
    rfl
  have hh := generated_unique hg (f.generated.push (s := -1) (Or.inr rfl) hl)
  change p.family = newFamily _ f.family f.domain (parameter f.family o.radius (-1) f.digit) (-1) ∧
    p.domain = _ ∧ p.coordinate = f.coordinate ∘ parameter f.family o.radius (-1) f.digit ∧
    p.external = _ at hh
  rw [heq] at hh
  refine ⟨f,rfl,hh.1,?_,?_,?_⟩
  · rw [hh.2.1,show p.ang = f.ang from rfl,← show f.digit = digitOf (f.ang d) from rfl,heq]
    rfl
  · rw [hh.2.2.2,show p.ang = f.ang from rfl,← show f.digit = digitOf (f.ang d) from rfl,heq]
    rfl
  rw [hh.2.2.1]; exact funext fun t => (f.physical_eq t).symm

theorem Parent.map (h : Parent u₀ p₀) : p₀.parentMap = u₀.localAction := by
  funext z
  rw [Stage.parentMap,h.family]
  rfl

theorem Parent.escape (h : Parent u₀ p₀) : p₀.parentExternal = u₀.escapingSet := by
  funext t
  rw [Stage.parentExternal,h.external]
  rfl

end LeanLibrary.EscapePaths
