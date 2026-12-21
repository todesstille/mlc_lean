module

public import LeanLibrary.ComplexDynamics.EscapePaths.StripBarrier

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


theorem Drift.circle (hd : Drift F A₀) (hD : IsOpen D) (h₀ : (0:ℂ) ∈ D)
    (hF : AnalyticOnNhd ℂ F D) (he : 0 < ε) :
    ∃ r ∈ Ioo 0 ε, sphere (0:ℂ) r ⊆ D ∧ ∃ η > 0, ∀ z ∈ sphere (0:ℂ) r, η ≤ ‖F z-z‖ := by
  obtain ⟨ρ,hρ,hh⟩ := Metric.mem_nhds_iff.mp
    (hd.near.and ((hD.eventually_mem h₀).and (ball_mem_nhds (0:ℂ) he)))
  let r := ρ/2
  have hr := half_pos hρ
  have hs : sphere (0:ℂ) r ⊆ ball 0 ρ :=
    sphere_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hρ))
  have hm : sphere (0:ℂ) r ⊆ D := fun _ hz => (hh (hs hz)).2.1
  have hc : ContinuousOn (fun z => ‖F z-z‖) (sphere 0 r) :=
    ((hF.continuousOn.mono hm).sub continuousOn_id).norm
  obtain ⟨u,hu,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hc
  have hu' := mem_sphere.mp hu
  rw [dist_zero_right] at hu'
  have hn := (hh (hs hu)).1 (norm_pos_iff.mp (by rwa [hu']))
  have hv := mem_ball_zero_iff.mp (hh (hs hu)).2.2
  refine ⟨r,⟨hr,hu'.symm.trans_lt hv⟩,hm,‖F u-u‖,norm_pos_iff.mpr (sub_ne_zero.mpr ?_),fun _ hz => hmin hz⟩
  intro hx
  rw [hx] at hn
  linarith

theorem RootFamily.circle (hg : RootFamily 0 F D G) (hd : Drift F A₀)
    (hD : IsOpen D) (h₀ : (0:ℂ) ∈ D) (hF : AnalyticOnNhd ℂ F D) (he : 0 < ε) :
    ∃ r ∈ Ioo 0 ε, ∃ L > 1, ∀ᶠ p in nearby 0,
      ∀ z ∈ sphere (0:ℂ) r, 4/L < ‖G p.1 (p.2,z)-z‖ := by
  obtain ⟨r,hr,hV,η,hη,hh⟩ := hd.circle hD h₀ hF he
  obtain ⟨L,hL⟩ := exists_gt (max 1 (4/(η/2)))
  have hp := (le_max_left ..).trans_lt hL
  have hx : 4/L < η/2 := by
    rw [div_lt_iff₀ (by linarith),mul_comm]
    exact (div_lt_iff₀ (half_pos hη)).mp ((le_max_right ..).trans_lt hL)
  refine ⟨r,hr,L,hp,?_⟩
  filter_upwards [hg.compact hF (isCompact_sphere _ _) hV (half_pos hη)] with p hu z hz
  have hb := norm_sub_norm_le (F z-z) (G p.1 (p.2,z)-z)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (F z) (G p.1 (p.2,z))] at hb
  linarith [(hu z hz).2,hh z hz]

end LeanLibrary.EscapePaths
