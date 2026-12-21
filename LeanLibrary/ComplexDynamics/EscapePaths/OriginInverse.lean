module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginMotion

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

def Origin.locate (f : Origin o) (p : ℂ × ℂ) :=
  invFunOn (f.inverseFatou p.1) (SignedFatouSheet.strip f.angle (ball 0 f.width) o.loss p.1)
    (scaled (f.angle p.1) p.2) - 1

theorem Origin.Early.unscale (_h : u₁.Early t w) :
    scaled (u₁.angle t) (u₁.attracting (t,w)) = u₁.inverseFatou t (w+1) := by
  simp only [scaled,attracting,mul_div_cancel₀ _ cv_nonzero,mul_div_cancel_left₀ _
    (show turn (u₁.angle t) ≠ 0 from Complex.exp_ne_zero _)]

theorem Origin.Early.locate (h : u₁.Early t w) :
    u₁.locate (t,u₁.attracting (t,w)) = w := by
  have hs := signed_sheet o.valid.pick h.1.inputs
    (show SheetVertex.Sign 1 from Or.inl rfl)
  change invFunOn (u₁.inverseFatou t) _ (scaled (u₁.angle t) (u₁.attracting (t,w)))-1 = w
  rw [h.unscale,sub_eq_iff_eq_add]
  exact (hs.injective t).leftInvOn_invFunOn (show w+1 ∈
    SignedFatouSheet.strip u₁.angle (ball 0 u₁.width) o.loss t from h.2)

theorem Origin.Early.injective (h : u₁.Early t w) (hv : u₁.Early t v)
    (he : u₁.attracting (t,w) = u₁.attracting (t,v)) : w = v := by
  exact h.locate.symm.trans ((congrArg (fun z => u₁.locate (t,z)) he).trans hv.locate)

theorem Origin.Early.inverse (h : u₁.Early t w) :
    AnalyticAt ℂ u₁.locate (t,u₁.attracting (t,w)) := by
  have hs := signed_sheet o.valid.pick h.1.inputs
    (show SheetVertex.Sign 1 from Or.inl rfl)
  have he := HolomorphicCollar.inverse_analytic hs (p := t)
    (y := scaled (u₁.angle t) (u₁.attracting (t,w))) ⟨w+1,h.2,h.unscale.symm⟩
  let L (p : ℂ × ℂ) := (p.1,scaled (u₁.angle p.1) p.2)
  have ha : AnalyticAt ℂ L (t,u₁.attracting (t,w)) :=
    analyticAt_fst.prod ((analyticAt_const.fun_mul analyticAt_snd).div
      ((turn_jet.1 _ (mem_univ _)).comp (f := u₁.angle ∘ Prod.fst)
        ((h.1.angle t h.2.1).comp (f := Prod.fst) analyticAt_fst)) (Complex.exp_ne_zero _))
  exact (he.comp (f := L) ha).fun_sub analyticAt_const

theorem OriginInlet.family (h : OriginInlet f₄ U) (hf : Divergent (fun n => (f₄ n).child.toFrame))
    (a : ℂ) : RootFamily a U inlet (fun n => (f₄ n).attracting) :=
  ⟨fun _ hw => (Origin.early_band hf a hw).mono fun _ hp => hp.analytic, h a⟩

theorem OriginInlet.find (h : OriginInlet f₄ (outValue U))
    (hf : Divergent (fun n => (f₄ n).child.toFrame)) (r : MarkedStrip.Parametrization g U)
    (a : ℂ) (hw : w ∈ inlet) (he : 0 < ε) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,outValue U w),
      ∃ v ∈ ball w ε, (f₄ p.1).Early p.2.1 v ∧ (f₄ p.1).attracting (p.2.1,v) = p.2.2 := by
  obtain ⟨M,hM,L,hL,hh⟩ := eventually_prod_iff.mp (Origin.early_band hf a (w := w) hw)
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


theorem OriginInlet.locate (h : OriginInlet f₄ (outValue U))
    (hf : Divergent (fun n => (f₄ n).child.toFrame)) (r : MarkedStrip.Parametrization g U)
    (a : ℂ) (hw : w ∈ inlet) :
    Tendsto (fun p : ℕ × ℂ × ℂ => (f₄ p.1).locate p.2)
      (atTop ×ˢ 𝓝 (a,outValue U w)) (𝓝 w) ∧
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,outValue U w),
      AnalyticAt ℂ (f₄ p.1).locate p.2 ∧
      (f₄ p.1).Early p.2.1 ((f₄ p.1).locate p.2) ∧
      (f₄ p.1).attracting (p.2.1,(f₄ p.1).locate p.2) = p.2.2 := by
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [h.find hf r a hw he] with p hp
    obtain ⟨v,hv,hh,heq⟩ := hp
    exact (show (f₄ p.1).locate p.2 = v from
      by simpa only [heq] using hh.locate) ▸ mem_ball.mp hv
  filter_upwards [h.find hf r a hw zero_lt_one] with ⟨n,t,y⟩ hp
  obtain ⟨v,_,hh,heq⟩ := hp
  change (f₄ n).attracting (t,v) = y at heq
  subst y
  simp only [hh.locate,hh.inverse,hh, and_self]

end LeanLibrary.EscapePaths
