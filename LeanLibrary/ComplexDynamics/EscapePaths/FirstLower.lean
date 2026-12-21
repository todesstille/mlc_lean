module

public import LeanLibrary.ComplexDynamics.EscapePaths.FirstAttachment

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

theorem OriginLimit.lower (hp : OriginLimit f₅ g S)
    (hc : StageLimit (children f₅) g₂ S₂) (h : OriginMap f₅ F D G)
    (hoff : OffsetLimit (children f₅) c) :
    ∃ Y U, Repeller g Y (1-e.loss) ∧ MarkedStrip.Parametrization g U ∧
      OutSector F (outValue Y) (outlet (-e.loss)) (normalizedCoeff g) ∧
      MovingOutlet (outValue Y) (outlet (-e.loss)) G (fun n => (f₅ n).escapingSet)
        (fun n => ((children f₅) n).escapingSet) (fun n => ((children f₅) n).repelling) (fun n => ((children f₅) n).angle)
        (fun n => ((children f₅) n).offset) ((children f₅) 0).direction c ∧
      ReadingMotion (children f₅) G F D (outValue Y) (outValue U) c ∧
      let V := filledDomain F D (outValue Y) (outValue U) (-e.loss) ((children f₅) 0).direction c
      let H := readMap F D (outValue Y) (outValue U) (-e.loss) ((children f₅) 0).direction c
      PanelMap H V g₂ ∧ Family H V (extended (children f₅) G) ∧ Matches (children f₅) (extended (children f₅) G) ∧
      Reads H V (extended (children f₅) G) (fun n => ((children f₅) n).escapingSet) ∧
      Rejects F D (outValue Y) (outlet (-e.loss)) V ((children f₅) 0).direction c := by
  obtain ⟨Y,hy,⟨w,hw⟩,ht⟩ := hc.repeller hp.child_germ hp.based
  have heq : 1-e.loss-1 = -e.loss := by ring
  have hb := out_chart hy
  rw [heq] at hb
  have hs := h.sheet
  have hd := h.disks
  have hg := h.family
  have he := h.matching
  have hr := h.reads
  have hout := covered_outlet (e := e) hy hw (hp.transfer hs hg he).2 (hp.disk hs hd hg he).2
  have hm := hp.motion hc h hoff hb.regular hb.injective
    (fun z hz => (out_small hy (z := z) (by rwa [heq])).2) ht
  obtain ⟨U,hu,hi⟩ := hc.inlet hp.child_germ hp.based
  have hx : Fitting (children f₅) G := hp.fits hc h
  rw [← (show (fun n => ((children f₅) n).parentExternal) = (fun n => (f₅ n).escapingSet)
    from funext fun n => (f₅ n).escape)] at hr
  have hread : ReadingMotion (children f₅) G F D (outValue Y) (outValue U) c :=
    ⟨fun a _ _ hv => hc.read_point hoff ht hi hu hs.fixed (hg.at_root turn_jet.2.1) hr a (hx a) hv⟩
  obtain ⟨hD,hF⟩ := hp.disk hs hd hg he
  have hh := hread.surface hc hx hoff ht hi (hg.at_root turn_jet.2.1)
    ((closedBall_subset_ball (by norm_num : (2:ℝ) < 27/8)).trans hD)
    hs.op hs.hol hm.analytic (inlet_analytic hu) (inlet_injective hu)
  obtain ⟨h₁,h₂,h₃⟩ := hread.filled hc hx
  exact ⟨Y,U,hy,hu,hout,hm,hread,hh,h₁,h₂,h₃,
    (calibrated_pair hy hu hD hF).reject ((children f₅) 0).sign_direction c⟩

end LeanLibrary.EscapePaths
