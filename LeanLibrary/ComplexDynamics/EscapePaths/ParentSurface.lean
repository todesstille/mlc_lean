module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReadingReject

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

variable {Yₙ Wₙ Zₙ : ℕ → ℂ × ℂ → ℂ} {ξ : ℂ × ℂ}


theorem calibrated_pair (hy : Repeller g Y (1-e.loss))
    (hu : MarkedStrip.Parametrization g U)
    (hd : ball (0:ℂ) (27/8) ⊆ D) (he : EqOn F (normalizeValue g) (ball 0 (27/8))) :
    AbelPair F D (outValue Y) (outValue U) (-e.loss) := by
  have heq : 1-e.loss-1 = -e.loss := by ring
  have hy' (z) (hz : z ∈ outlet (-e.loss)) : outValue Y z ∈ ball (0:ℂ) (27/8) :=
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (out_small hy (z := z) (by rwa [heq])).2 (by norm_num))
  have hu' (z) (hz : z ∈ inlet) : outValue U z ∈ ball (0:ℂ) (27/8) :=
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (inlet_bound hu hz) (by norm_num))
  refine ⟨fun _ h => hd (hy' _ h),fun _ h => hd (hu' _ h),?_,
    fun _ h => (he (hu' _ h)).trans (inlet_abel hu h)⟩
  intro w hw hv
  rw [he (hy' _ hw)]
  exact out_abel hy (by rwa [heq]) (by rwa [heq])

variable {f₃ : ℕ → Stage e.selection (d+1)}

/-- Geometric and analytic conclusions on the union of all finite readings
and zero. Covering and bounds on the central component are separate issues. -/
theorem Parent.surface (h : ∀ n, Parent (f₂ n) (f₃ n))
    (hp : StageLimit f₂ g S) (hc : StageLimit f₃ g₂ S₂)
    (hs : Sheet F D) (hd : DisksAt F D 1) (hg : Family F D G) (he : Matches f₂ G)
    (hr : Reads F D G (fun n => (f₂ n).escapingSet)) (hoff : OffsetLimit f₃ c) :
    ∃ Y U, Repeller g Y (1-e.loss) ∧ MarkedStrip.Parametrization g U ∧
      OutSector F (outValue Y) (outlet (-e.loss)) (normalizedCoeff g) ∧
      MovingOutlet (outValue Y) (outlet (-e.loss)) G (fun n => (f₂ n).escapingSet)
        (fun n => (f₃ n).escapingSet) (fun n => (f₃ n).repelling) (fun n => (f₃ n).angle)
        (fun n => (f₃ n).offset) (f₃ 0).direction c ∧
      ReadingMotion f₃ G F D (outValue Y) (outValue U) c ∧
      let V := filledDomain F D (outValue Y) (outValue U) (-e.loss) (f₃ 0).direction c
      let H := readMap F D (outValue Y) (outValue U) (-e.loss) (f₃ 0).direction c
      PanelMap H V g₂ ∧ Family H V (extended f₃ G) ∧ Matches f₃ (extended f₃ G) ∧
      Reads H V (extended f₃ G) (fun n => (f₃ n).escapingSet) ∧
      Rejects F D (outValue Y) (outlet (-e.loss)) V (f₃ 0).direction c := by
  obtain ⟨Y,hy,hout,hm⟩ := Parent.actual_outlet h hp hc hs hd hg he hoff
  obtain ⟨U,hu,hi⟩ := hc.inlet (Parent.germ h hp) hp.based
  have hx : Fitting f₃ G := Parent.fits h hp hc hs hd hg he
  have ht : OutletLimit f₃ (outValue Y) := fun a => (hm.chart a).limit
  rw [← (show (fun n => (f₃ n).parentExternal) = (fun n => (f₂ n).escapingSet)
    from funext fun n => (h n).escape)] at hr
  have hread : ReadingMotion f₃ G F D (outValue Y) (outValue U) c :=
    ⟨fun a _ _ hv => hc.read_point hoff ht hi hu hs.fixed (hg.at_root turn_jet.2.1) hr a (hx a) hv⟩
  obtain ⟨hD,hF⟩ := hp.disk hs hd hg he
  have hh := hread.surface hc hx hoff ht hi (hg.at_root turn_jet.2.1)
    ((closedBall_subset_ball (by norm_num : (2:ℝ) < 27/8)).trans hD)
    hs.op hs.hol hm.analytic (inlet_analytic hu) (inlet_injective hu)
  obtain ⟨h₁,h₂,h₃⟩ := hread.filled hc hx
  exact ⟨Y,U,hy,hu,hout,hm,hread,hh,h₁,h₂,h₃,
    (calibrated_pair hy hu hD hF).reject (f₃ 0).sign_direction c⟩

end LeanLibrary.EscapePaths
