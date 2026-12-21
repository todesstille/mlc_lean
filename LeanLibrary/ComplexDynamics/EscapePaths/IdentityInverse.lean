module

public import LeanLibrary.ComplexDynamics.EscapePaths.IdentitySheet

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


theorem RootFamily.lookup_near (h : RootFamily a id (ball v (3*r)) G) (hr : 0 < r)
    (hz : z ∈ ball v (r/2)) (hε : 0 < ε) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z),
      AnalyticAt ℂ (lookup G v r p.1) p.2 ∧ lookup G v r p.1 p.2 ∈ ball z ε ∧
      G p.1 (p.2.1,lookup G v r p.1 p.2) = p.2.2 := by
  obtain ⟨ρ,hρ,hh⟩ := h.sheet_near hr
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  have hc := h.covers isOpen_ball (fun _ _ => analyticAt_id)
    (ball_subset_ball (by linarith : r/2 ≤ 3*r) hz) (by simp) (lt_min hε hd)
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.1)
      (atTop ×ˢ 𝓝 (a,z)) (𝓝 a) := continuousAt_fst.tendsto.comp tendsto_snd
  filter_upwards [tendsto_fst.eventually hh,hc,ht.eventually
    (isOpen_ball.eventually_mem (mem_ball_self hρ))] with ⟨n,t,y⟩ hn hy hp
  obtain ⟨u,hu,_,he⟩ := hy
  have hm := hb (ball_subset_ball (min_le_right ..) hu)
  have heq : frozen G n t u = y := he
  let V (t : ℂ) := {w | t ∈ ball a ρ ∧ w ∈ ball v (r/2)}
  have hloc : ∀ᶠ q : ℂ × ℂ in 𝓝 (t,y), V q.1 = ball v (r/2) := by
    filter_upwards [continuousAt_fst.eventually (isOpen_ball.eventually_mem
      (show t ∈ ball a ρ from hp))] with q hq
    ext1 x
    exact and_iff_right hq
  have hi := HolomorphicCollar.inverse_analytic hn (p := t) (y := y) ⟨u,⟨hp,hm⟩,heq⟩
  have hx : InjOn (frozen G n t) (ball v (r/2)) := by
    rw [← hloc.self_of_nhds]
    exact hn.injective t
  have hl : lookup G v r n (t,y) = u := by
    rw [lookup,← heq]
    exact hx.leftInvOn_invFunOn hm
  refine ⟨hi.congr (hloc.mono fun q hq => ?_),?_⟩
  · exact congrArg (fun A => invFunOn (frozen G n q.1) A q.2) hq
  change lookup G v r n (t,y) ∈ ball z ε ∧ G n (t,lookup G v r n (t,y)) = y
  rw [hl]
  exact ⟨ball_subset_ball (min_le_left ..) hu,he⟩

theorem RootFamily.lookup_flow (h : RootFamily a id (ball v (3*r)) G) (hr : 0 < r)
    (hz : z ∈ ball v (r/2)) :
    Flow (a,z) (lookup G v r) z ∧ ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z),
      G p.1 (p.2.1,lookup G v r p.1 p.2) = p.2.2 := by
  have he := h.lookup_near hr hz one_pos
  refine ⟨⟨he.mono fun _ hr => hr.1,Metric.tendsto_nhds.mpr ?_⟩,he.mono fun _ hr => hr.2.2⟩
  intro ε hε
  exact (h.lookup_near hr hz hε).mono fun _ hp => hp.2.1

end LeanLibrary.EscapePaths
