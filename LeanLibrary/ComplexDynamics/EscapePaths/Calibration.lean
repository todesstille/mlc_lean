module

public import LeanLibrary.ComplexDynamics.EscapePaths.OutgoingCover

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

structure Calibration where
  profile : Profile
  label : (ℂ → ℂ) → ℂ → ℂ
  restriction : Operator
  strip : Operator
  time : ℕ
  accuracy : ℝ
  loss : ℝ
  scale : ℝ
  pos : 0 < scale
  valid : CalibratedPanel.Precise accuracy profile time 3 loss scale label restriction strip

theorem calibration_exists : Nonempty Calibration := by
  obtain ⟨ε,_,_,_,C,_,hl⟩ := CalibratedPanel.operators (le_refl 2) (le_refl 3)
  obtain ⟨l,h⟩ := hl.exists
  obtain ⟨δ,hd,p,L,O,T,e⟩ := h 3
  exact ⟨p,L,O,T,l,ε,C,δ,hd,e⟩

variable {e : Calibration}

def Calibration.right (e : Calibration) (a : ℂ) : Prop :=
  a ∈ ball (0:ℂ) e.scale ∧ a ≠ 0 ∧ |a.im| ≤ a.re

def Calibration.chart (e : Calibration) (g : ℂ → ℂ) (S : Set ℂ) (a : ℂ) :=
  e.strip g S a 1

theorem Calibration.normalized (hg : Based g S) (ha : e.right a) :
    NormalizedTransit.Normalized g a (a⁻¹.re-e.loss+1) (e.chart g S a) := by
  obtain ⟨_,_,_,_,_,N,t,r,_,hp,_⟩ := e.valid.parent hg ha.1 ha.2.1 ha.2.2
    (show SheetVertex.Sign 1 from Or.inl rfl)
  have he : Framed g a (e.chart g S a) (a⁻¹.re-e.loss+1) e.profile.H e.profile.n :=
    ⟨_,r,_,_,N,t,hp⟩
  exact he.data.2

structure Canonical (e : Calibration) (F U g : ℂ → ℂ) : Prop where
  repeller : Repeller F g (1-e.loss)
  trace : ∃ j Z, OutgoingRigidity.Trace g U F OutgoingPassage.core (1-e.loss)
    e.profile.H (330*e.profile.n) j Z

theorem Canonical.unique (hg : Canonical e F U g) (hy : Canonical e F U Y)
    (hb : F ∈ baseClass) (hu : RegularOrbit.Reference F U) :
    EqOn g Y (outlet (1-e.loss)) := by
  obtain ⟨i,S,hs⟩ := hg.trace
  obtain ⟨j,T,ht⟩ := hy.trace
  have ha : OutgoingRigidity.Trace g U F OutgoingPassage.core (1-e.loss)
      e.profile.H (330*e.profile.n) (max i j) S :=
    ⟨hs.toChart,hs.decay,fun w hw n hn => hs.returns w hw n ((le_max_left ..).trans hn)⟩
  have hc : OutgoingRigidity.Trace Y U F OutgoingPassage.core (1-e.loss)
      e.profile.H (330*e.profile.n) (max i j) T :=
    ⟨ht.toChart,ht.decay,fun w hw n hn => ht.returns w hw n ((le_max_right ..).trans hn)⟩
  exact ha.unique hc ((TwistedDomains.univalent_base hb).mono OutgoingPassage.core_small)
    (hu.injective.mono fun _ hw => hw.1.le)

theorem canonical_exists (e : Calibration) (hb : Based F S) (hu : RegularOrbit.Reference F U) :
    ∃ g, Canonical e F U g := by
  let α (n : ℕ) := ((n:ℂ)+1)⁻¹
  have ht : Tendsto (fun n : ℕ => (α n)⁻¹.re) atTop atTop := by
    simp only [α,inv_inv,add_re,one_re,natCast_re]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hα : Tendsto α atTop (𝓝 0) := by
    have hh := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1:ℝ)))).inv_tendsto_atTop
    simpa [α,comp_def] using (continuous_ofReal.continuousAt.tendsto.comp hh)
  have hh := BaseLimit.rotate (h := fun _ => F) (T := fun _ => S) (M := fun _ => id)
    hα hb (fun _ _ => AnalyticMotion.stationary analyticAt_id) (fun _ _ hz => ⟨hz,rfl⟩)
  obtain ⟨g,Z,j,_,hr,_,hZ⟩ := calibrated e.valid hb hu hh ht (Ω := fun _ => S)
    (i₀ := fun _ => 1) (by
      filter_upwards [hα.eventually (ball_mem_nhds _ e.pos)] with n hn
      have ha : α n = ((((n:ℝ)+1)⁻¹:ℝ):ℂ) := by simp [α]
      refine ⟨hb,hn,?_,?_,Or.inl rfl⟩
      · rw [ha]; exact ofReal_ne_zero.mpr (by positivity)
      rw [ha,ofReal_im,abs_zero,ofReal_re]; positivity)
  exact ⟨g,hr,j,Z,hZ⟩

end LeanLibrary.EscapePaths
