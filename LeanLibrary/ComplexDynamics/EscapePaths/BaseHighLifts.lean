module

public import LeanLibrary.ComplexDynamics.EscapePaths.BaseConeTouch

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


def HighLifts (F : ℂ → ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) (s : ℂ) (ρ : ℝ) :=
  ∀ {g η₀ r}, LogSheet F D g s η₀ r →
    ∃ Yₙ v, ∃ m : ℤ, ∃ H > max r 0, TraceCone Yₙ ρ v (returnTest s E) E ∧
      ∀ z ∈ steepSide η₀ ρ H, ∀ a, InverseAt G Yₙ s a z (g (z+m))

theorem OriginLimit.high_lifts (h : OriginLimit f₅ F S)
    (hp : Slanted e ρ L) (hu : MarkedStrip.Parametrization Qzero U)
    (ho : FirstOutlet f₅ Y)
    (hc : Port Q₀ D₀ Y (outValue U) (-e.loss) (f₅ 0).direction 0 A₀ X)
    (hf : Family X (FirstPortSet Y U (-e.loss) (f₅ 0).direction)
      (originExtended f₅ baseAction)) :
    HighLifts X (FirstPortSet Y U (-e.loss) (f₅ 0).direction) (originExtended f₅ baseAction)
      (fun n => (f₅ n).escapingSet) (f₅ 0).direction (1/16) := by
  have hi := h.base_inlet hu
  obtain ⟨Wₙ,Vₙ,v,M,_,hd⟩ := h.gate hp hi (hc.charts.omits 1 (show (1:ℂ) ∈ EscapePaths.inlet by change 0 < (1:ℂ).re; simp))
  have hb := hi.band h.large (origin_fits f₅)
  have hm := hb.middle (inlet_decay hu) (base_family.at_root turn_jet.2.1)
    (normalized_drift base_based) base_planar.op (base_bound (mem_ball_self (by norm_num))) base_planar.hol
  have ht := Gate.base_cone (B := fun n => (f₅ n).angle) hd hm hb.large hp.narrow hp.pos
  have he := hd.base_touch hb.large
  intro g η₀ r hg
  obtain ⟨q,hq,_⟩ := base_arc
  obtain ⟨A,B,Z,R,b,δ,k,m,hw⟩ :=
    hc.wing_reading_planar base_planar (base_branches hu) hq hg
  obtain ⟨hv,T,hL,hx⟩ := hw.full.base_value hu hg.sign
  subst b
  obtain ⟨r',hr,hδ,Zₙ,hs,hz⟩ := hw.section_at.motion ho base_planar.fixed
    (base_family.at_root turn_jet.2.1) base_reads (by norm_num)
  have ht' := ht.project hz hr ((hw.section_at.regular _ _) 4
    (mem_ball_self hw.section_at.pos)).continuousAt
  have he' := he.insert (projectedSection Zₙ (f₅ 0).direction (fun n => (f₅ n).offset))
  have hl := (inlet_decay hu).zero.const_sub (4:ℂ)
  rw [sub_zero] at hl
  obtain ⟨N,hN,hn⟩ := wing_at hg.sign (hl.eventually (ball_mem_nhds _ hr)) T
  have hh (z) (hz' : z ∈ far N) (a : ℂ) : InverseAt (originExtended f₅ baseAction)
      (insertAt (projectedSection Zₙ (f₅ 0).direction (fun n => (f₅ n).offset)) (fun n => (f₅ n).second))
      (f₅ 0).direction a z (tipProjection Z (f₅ 0).direction 0 (B z)) := by
    have hu' := wing_inlet ((hw.branch.nonneg.trans hw.full.later.le).trans (hL.trans hN).le)
      (show z ∈ wing η₀ N from Or.inl hz')
    have hv := hn _ (Or.inl hz')
    have hf' := (h.fast_read (origin_fits f₅)).at_tip (f₅ 0).sign_direction hs hz hu'
      hv (hw.section_at.inside (ball_subset_ball hδ hv)) (hi.second h.large a hu')
    rw [show B z = 4-outValue U z from hx (wing_mono hN.le (Or.inl hz'))]
    exact hf'
  obtain ⟨H,hH,hH'⟩ := hw.high_inverse ht' (by norm_num) he' hf hg hh
  exact ⟨_,_,m,H,hH,ht',hH'⟩

end LeanLibrary.EscapePaths
