module

public import LeanLibrary.ComplexDynamics.EscapePaths.SignedApproach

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

theorem InvariantArc.path_from_attachments (h : InvariantArc F D q σ) (hi : Injective q)
    (s : Sheet F D) (hd : Drift F A₀) (hn : deriv F 0 ≠ 0)
    (p : BoundaryLoop D b) (hg : Family F D G) (hr : Reads F D G E)
    (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1)
    (hh : FirstAttachments F D (transient F D) G E (target (b 0)) W 0)
    (hu : IsOpen V) (hU : AnalyticOnNhd ℂ U V) (hj : InjOn U V)
    (hv : OutSector F U V A₀) :
    ∃ f H l, Continuous f ∧ (∀ t, f t ∈ V ∧ U (f t) ∈ transient F D) ∧ f 1 = f 0 + 1 ∧
      NearPath 0 (U ∘ f) H ∧ ReturnTo 0 D G E H W l := by
  have h₀ : turn 0 = 1 := turn_one_iff.mpr ⟨0,by norm_num⟩
  obtain ⟨l,_,hZ,hp⟩ := (h.mark hi s hd hn (p.outside 0)).exists
  obtain ⟨ε,hε,he⟩ := hv
  obtain ⟨n,⟨f,H,hf',hH,hstart,hstop,hf₀⟩,he'⟩ :=
    ((hZ.deep_in s h.cut h.exterior (transient_back F D) h.exterior.contains_transient
      (hg.at_root h₀) hr p hw hm hh hp hd hε).and he).exists
  obtain ⟨l',hl',hm',hs',heq⟩ := PassageLimit.parametrize_of_inj hu hU hj hf'.cont
    (by rw [hstart,hstop,hZ.shift]) (fun t => he' _ (h.cut.complement
      (h.exterior.contains_transient (hf₀ t).1)).1 (hf₀ t).2)
  rw [← heq] at hf' hf₀
  exact ⟨l',H,l+n,hl',fun t => ⟨hm' t,(hf₀ t).1⟩,hs',hf',hH⟩

theorem MovingOutlet.from_attachments (h : MovingOutlet U V G E E₁ Tₙ B B₁ s c)
    (hj : Rejects F D U V K s c)
    (ha : InvariantArc F D q σ) (hi : Injective q)
    (hF : Sheet F D) (hd : Drift F A₀) (hn : deriv F 0 ≠ 0)
    (p : BoundaryLoop D b) (hg : Family F D G) (hr : Reads F D G E)
    (hw : TargetMotion E (target ∘ b) W) (hm : Meets W W 0 1)
    (ht : FirstAttachments F D (transient F D) G E (target (b 0)) W 0)
    (hv : OutSector F U V A₀) :
    ∃ b₁ W₁, BoundaryLoop K b₁ ∧ LogMotion E₁ b₁ W₁ ∧
      ∃ f H l C, Continuous f ∧ (∀ t, f t ∈ V ∧ U (f t) ∈ transient F D) ∧ f 1 = f 0 + 1 ∧
        NearPath 0 (U ∘ f) H ∧ ReturnTo 0 D G E H W l ∧
        (∀ a, LocalLift a Tₙ f C (resample B H)) ∧
        (∀ a, ∀ᶠ p in nearby a, C p.1 1 p.2 = C p.1 0 p.2 + 1) ∧
        ∀ t, ∃ u, b₁ t = s * f u + c ∧ ∀ n z, W₁ n t z = s * C n u z + B₁ n z := by
  obtain ⟨f,H,l,hf,hf₁,hs,hp,hR⟩ := ha.path_from_attachments hi hF hd hn p hg hr hw hm ht
    h.op h.analytic h.inj hv
  obtain ⟨C,hC,h₁,h₂⟩ := h.up hf (fun t => (hf₁ t).1) hs hp hR
  obtain ⟨b₁,W₁,hh,hl,hb⟩ := signed_motion h.sign (fun a => (hC a).path) hs h₁ h.offset h.shift
    (fun t => hj _ (hf₁ t).1 (hf₁ t).2) h₂
  exact ⟨b₁,W₁,hh,hl,f,H,l,C,hf,hf₁,hs,hp,hR,hC,h₁,hb⟩

end LeanLibrary.EscapePaths
