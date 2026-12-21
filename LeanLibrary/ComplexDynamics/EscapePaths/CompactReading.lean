module

public import LeanLibrary.ComplexDynamics.EscapePaths.LogBounds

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

open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.EndMultiplier
open LeanLibrary.MarkedAtlas LeanLibrary.PhysicalFlight LeanLibrary.HighTransit
open LeanLibrary.CylinderEnd LeanLibrary.LiftSeam LeanLibrary.PerturbedAtlas
open LeanLibrary.SectorAtlas
open LeanLibrary.CubicLog LeanLibrary.ModelCollar LeanLibrary.DeckTransit
variable {H₁ D₁ r₁ : ℝ} {T₁ φ₁ : ℂ → ℂ}


theorem RootFamily.history (h : RootFamily a F D G) (hc : IsClosed K)
    (hk : K ⊆ D) (hφ : Tendsto φ atTop atTop) {b : ℕ → ℂ}
    (ht : Tendsto b atTop (𝓝 a)) (hx : Tendsto x atTop (𝓝 v)) (hy : Tendsto y atTop (𝓝 p))
    (he : ∀ᶠ n in atTop, History (frozen G (φ n) (b n)) K (x n) (y n) k) :
    History F D v p k := by
  induction k generalizing x v with
  | zero =>
    exact ⟨by simp,tendsto_nhds_unique_of_eventuallyEq hx hy (he.mono fun _ hh => hh.value)⟩
  | succ k ih =>
    have hv := hk (hc.mem_of_tendsto hx (he.mono fun _ hh => hh.start))
    have hz := (h.limit v hv).comp (hφ.prodMk (ht.prodMk_nhds hx))
    have hh := ih hz (he.mono fun _ hh => hh.drop)
    refine ⟨?_,by rw [iterate_succ_apply,hh.value]⟩
    intro i hi
    cases i with
    | zero => exact hv
    | succ i =>
      rw [iterate_succ_apply]
      exact hh.inside i (by omega)

theorem slice_limit {y₀ : ℂ} {P : ℕ → ℂ → ℂ → ℂ}
    (h : Tendsto (fun p : ℕ × ℂ × ℂ => P p.1 p.2.1 p.2.2)
      (atTop ×ˢ 𝓝 (a,v)) (𝓝 y₀)) :
    Tendsto (fun n => P n a v) atTop (𝓝 y₀) :=
  h.comp (show Tendsto (fun n : ℕ => (n,a,v)) atTop
    (atTop ×ˢ 𝓝 (a,v)) from tendsto_id.prodMk tendsto_const_nhds)

theorem StageLimit.core_limit (h : StageLimit f₀ g S) (hv : v ∈ ball (0:ℂ) (27/8)) :
    Tendsto (fun n => normalizeValue ((f₀ n).baseMap 0) v) atTop (𝓝 (normalizeValue g v)) :=
  slice_limit (P := fun n a => normalizeValue ((f₀ n).baseMap a)) (h.local_value 0 hv)

theorem core_ne (h : Based g S) (hv : v ∈ ball (0:ℂ) (27/8)) (hn : v ≠ 0) :
    normalizeValue g v ≠ 0 := by
  intro he
  exact mul_ne_zero cv_nonzero hn (based_zero h (scale_small (mem_ball_zero_iff.mp hv))
    ((div_eq_zero_iff.mp he).resolve_right cv_nonzero))

theorem StageLimit.overlaps (h : StageLimit f₂ g S) (hf : Fitting f₂ G)
    (hv : v ∈ ball (0:ℂ) (27/8)) (hn : v ≠ 0) (hh : ‖normalizeValue g v‖ < e.edge) :
    ∃ x y : ℕ → ℂ, ∀ᶠ n in atTop,
      Overlap (f₂ n) (frozen G n ((f₂ n).angle 0)) 0 v (x n) (y n) := by
  let T (n : ℕ) (x y : ℂ) := Overlap (f₂ n) (frozen G n ((f₂ n).angle 0)) 0 v x y
  have ht : Tendsto (fun n : ℕ => (n,(0:ℂ))) atTop (nearby 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  have he : ∀ᶠ n in atTop, ∃ x y, T n x y := by
    filter_upwards [ht.eventually (Stage.spacious h.large 0),ht.eventually (hf 0),
      (h.core_limit hv).norm.eventually (gt_mem_nhds hh)] with n hp hx hu
    exact hp.overlap hx hn (mem_ball_zero_iff.mp (scale_small (mem_ball_zero_iff.mp hv))) hu
  choose! x y hxy using (show ∀ n : ℕ, (∃ x y, T n x y) → ∃ x y, T n x y from fun _ hh => hh)
  exact ⟨x,y,he.mono hxy⟩

end LeanLibrary.EscapePaths
