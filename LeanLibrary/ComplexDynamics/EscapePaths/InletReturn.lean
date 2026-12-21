module

public import LeanLibrary.ComplexDynamics.EscapePaths.InletInverse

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


def inlet := {z : ℂ | 0 < z.re}

theorem inlet_open : IsOpen inlet := isOpen_lt continuous_const continuous_re

theorem inlet_add (h : w ∈ inlet) : w+1 ∈ AttractingSector.target := by
  change 1 ≤ (w+1).re
  simp only [add_re,one_re]; exact le_add_of_nonneg_left (le_of_lt (show 0 < w.re from h))

theorem inlet_analytic (r : MarkedStrip.Parametrization g U) :
    AnalyticOnNhd ℂ (outValue U) inlet :=
  fun _ hz => ((r.analytic _ (inlet_add hz)).comp
    (f := fun z : ℂ => z+1) (analyticAt_id.fun_add analyticAt_const)).div_const

theorem inlet_injective (r : MarkedStrip.Parametrization g U) :
    InjOn (outValue U) inlet :=
  fun _ hz _ hw he => add_right_cancel (r.injective (inlet_add hz) (inlet_add hw)
    ((div_left_inj₀ cv_nonzero).mp he))

theorem inlet_ne (r : MarkedStrip.Parametrization g U) (hw : w ∈ inlet) :
    outValue U w ≠ 0 := div_ne_zero (r.small _ (inlet_add hw)).1 cv_nonzero

theorem inlet_abel (r : MarkedStrip.Parametrization g U) (hz : z ∈ inlet) :
    normalizeValue g (outValue U z) = outValue U (z+1) := by
  rw [normalizeValue,outValue,mul_div_cancel₀ _ cv_nonzero,r.add _ (inlet_add hz)]
  rfl

theorem inlet_bound (r : MarkedStrip.Parametrization g U) (hz : z ∈ inlet) :
    ‖outValue U z‖ ≤ 27/20 := by
  have hh := (r.small _ (inlet_add hz)).2
  rw [outValue,norm_div,show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  linarith

theorem InletLimit.family (h : InletLimit f₀ U) (hf : Divergent (fun n => (f₀ n).toFrame))
    (a : ℂ) : RootFamily a U inlet (fun n => (f₀ n).attracting) :=
  ⟨fun _ hw => (Stage.early_band hf a hw).mono fun _ hp => hp.analytic, h a⟩

theorem InletLimit.find (h : InletLimit f₀ (outValue U))
    (hf : Divergent (fun n => (f₀ n).toFrame)) (r : MarkedStrip.Parametrization g U)
    (a : ℂ) (hw : w ∈ inlet) (he : 0 < ε) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,outValue U w),
      ∃ v ∈ ball w ε, (f₀ p.1).Early p.2.1 v ∧ (f₀ p.1).attracting (p.2.1,v) = p.2.2 := by
  obtain ⟨M,hM,L,hL,hh⟩ := eventually_prod_iff.mp (Stage.early_band hf a (w := w) hw)
  obtain ⟨X,hX,Y,hY,hXY⟩ := mem_prod_iff.mp (show {u | L u} ∈ 𝓝 a ×ˢ 𝓝 w from by rw [← nhds_prod_eq]; exact hL)
  obtain ⟨ρ,hρ,hd⟩ := Metric.mem_nhds_iff.mp hY
  have hi := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (inlet_analytic r _ hw)).mp
    ⟨inlet,inlet_open.mem_nhds hw,inlet_injective r⟩
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.1) (atTop ×ˢ 𝓝 (a,outValue U w)) (𝓝 a) :=
    continuousAt_fst.tendsto.comp tendsto_snd
  filter_upwards [tendsto_fst.eventually (eventually_mem_set.mpr hM),
    ht.eventually (eventually_mem_set.mpr hX),(h.family hf a).covers inlet_open
      (inlet_analytic r) hw hi (lt_min he hρ)] with p hn hx hv
  obtain ⟨v,hv,_,heq⟩ := hv
  exact ⟨v,ball_subset_ball (min_le_left ..) hv,
    hh hn (hXY (show (p.2.1,v) ∈ X ×ˢ Y from ⟨hx,hd (ball_subset_ball (min_le_right ..) hv)⟩)),heq⟩


theorem InletLimit.locate (h : InletLimit f₀ (outValue U))
    (hf : Divergent (fun n => (f₀ n).toFrame)) (r : MarkedStrip.Parametrization g U)
    (a : ℂ) (hw : w ∈ inlet) :
    Tendsto (fun p : ℕ × ℂ × ℂ => (f₀ p.1).locate p.2)
      (atTop ×ˢ 𝓝 (a,outValue U w)) (𝓝 w) ∧
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,outValue U w),
      AnalyticAt ℂ (f₀ p.1).locate p.2 ∧
      (f₀ p.1).Early p.2.1 ((f₀ p.1).locate p.2) ∧
      (f₀ p.1).attracting (p.2.1,(f₀ p.1).locate p.2) = p.2.2 := by
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [h.find hf r a hw he] with p hp
    obtain ⟨v,hv,hh,heq⟩ := hp
    exact (show (f₀ p.1).locate p.2 = v from
      by simpa only [heq] using hh.locate) ▸ mem_ball.mp hv
  filter_upwards [h.find hf r a hw zero_lt_one] with ⟨n,t,y⟩ hp
  obtain ⟨v,_,hh,heq⟩ := hp
  change (f₀ n).attracting (t,v) = y at heq
  subst y
  simp only [hh.locate,hh.inverse,hh, and_self]

end LeanLibrary.EscapePaths
