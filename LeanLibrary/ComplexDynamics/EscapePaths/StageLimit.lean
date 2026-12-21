module

public import LeanLibrary.ComplexDynamics.EscapePaths.LocalDrift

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

/-- Information extracted from actual physical charts. No extension
of the maps or the marked exit paths is assumed. -/
structure StageLimit (f : ℕ → Stage o d) (g : ℂ → ℂ) (S : Set ℂ) : Prop where
  large : Divergent (fun n => (f n).toFrame)
  signs : SameSigns (fun n => (f n).toFrame)
  based : Based g S
  base : ∀ z ∈ S, AnalyticMotion.Moves (fun n => (f n).baseMap 0) g z
  family : Family (normalizeValue g) (ball 0 (27/8)) (fun n => (f n).localAction)

theorem StageLimit.along (h : StageLimit f₀ g S) (hp : Tendsto φ atTop atTop) :
    StageLimit (f₀ ∘ φ) g S := by
  refine ⟨h.large.along hp,fun n i hi => (h.signs _ i hi).trans (h.signs _ i hi).symm,
    h.based,fun z hz => (h.base z hz).subsequence hp,?_⟩
  apply Stage.family_of_zero (f₀ := f₀ ∘ φ) (h.large.along hp)
  intro z hz
  have he : Tendsto (fun p : ℕ × ℂ => (φ p.1,(0:ℂ),p.2)) (atTop ×ˢ 𝓝 z)
      (atTop ×ˢ 𝓝 ((0:ℂ),z)) :=
    (hp.comp tendsto_fst).prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  have ht := (h.family.limit 0 z hz).comp he
  rw [turn_jet.2.1,one_mul] at ht
  exact ht

theorem bad_limit (o : Selection) (hd : 0 < d) (hn : ¬ Supply d) :
    ∃ (f : ℕ → Stage o d) (g : ℂ → ℂ) (S : Set ℂ), StageLimit f g S ∧
      ∀ n : ℕ, ¬ Crossing (f n).phase (n+1) := by
  obtain ⟨f,hf,hs,hb⟩ := bad_stages o hd hn
  obtain ⟨φ,g,S,hφ,hg,hm,hu⟩ := Stage.local_limit (f₀ := f) hf
  refine ⟨f ∘ φ,g,S,⟨hf.along hφ.tendsto_atTop,
    fun n i hi => (hs _ i hi).trans (hs _ i hi).symm,hg,hm,hu⟩,?_⟩
  intro n hc
  exact hb _ (crossing_mono hc (by gcongr; exact hφ.id_le _))

theorem StageLimit.matching (h : StageLimit f₀ g S) (s : Sheet F D) (b : Family F D G)
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 ((0:ℂ),(0:ℂ)),
      G p.1 p.2 = (f₀ p.1).localAction p.2) : F =ᶠ[𝓝 0] normalizeValue g := by
  obtain ⟨_,ha,_,hb,hu⟩ := eventually_prod_iff.mp he
  have hv := (continuous_const.prodMk continuous_id).continuousAt.tendsto
    (x := (0:ℂ)) (f := fun z : ℂ => ((0:ℂ),z))
  filter_upwards [s.op.eventually_mem s.inside,
    isOpen_ball.eventually_mem (mem_ball_self (x := (0:ℂ)) (by norm_num : (0:ℝ) < 27/8)),
    hv.eventually hb] with z hz hz' hw
  have hv' : Tendsto (fun n : ℕ => (n,(0:ℂ),z)) atTop (atTop ×ˢ 𝓝 ((0:ℂ),z)) :=
    tendsto_id.prodMk tendsto_const_nhds
  have hx := tendsto_nhds_unique_of_eventuallyEq ((b.limit 0 z hz).comp hv')
    ((h.family.limit 0 z hz').comp hv') (ha.mono fun _ hn => hu hn hw)
  simpa only [turn_jet.2.1,one_mul] using hx

end LeanLibrary.EscapePaths
