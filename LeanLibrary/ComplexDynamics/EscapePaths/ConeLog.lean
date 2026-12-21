module

public import LeanLibrary.ComplexDynamics.EscapePaths.ConeFaces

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


structure FixedLog (F Z : ℂ → ℂ) (V : Set ℂ) : Prop where
  regular : AnalyticOnNhd ℂ Z V
  projects : ∀ z ∈ V, target (Z z) = F z

theorem cheek_point (H₀ : ℝ) (hs : s = 1 ∨ s = -1) :
    (cheek s H₀ ∩ spine).Nonempty := by
  rcases hs with rfl|rfl
  · refine ⟨2+↑(H₀+200)*I,?_⟩
    norm_num [cheek,spine]
  refine ⟨2-↑(H₀+200)*I,?_⟩
  norm_num [cheek,spine]

theorem face_log (hs : s = 1 ∨ s = -1) (ha : AnalyticOnNhd ℂ F (cheek s H₀))
    (hn : ∀ z ∈ cheek s H₀, F z ≠ 0) (hc : ContinuousOn Λ spine)
    (he : ∀ z ∈ cheek s H₀ ∩ spine, target (Λ z) = F z) :
    ∃ Z, FixedLog F Z (cheek s H₀) ∧ EqOn Z Λ (cheek s H₀ ∩ spine) := by
  obtain ⟨u,hu⟩ := cheek_point H₀ hs
  obtain ⟨Y,hY,hi,hp⟩ := lift_turn (cheek_open _ _) (cheek_convex _ _) ha hn hu.1
    (show turn (-(Λ u)) = F u from he _ hu)
  have ht : FixedLog F (fun z => -Y z) (cheek s H₀) :=
    ⟨fun z hz => (hY z hz).neg,fun z hz => by rw [target,neg_neg,hp z hz]⟩
  refine ⟨_,ht,equal_lifts ((cheek_convex _ _).inter spine_convex).isPreconnected hu
    (ht.regular.continuousOn.mono inter_subset_left) (hc.mono inter_subset_right)
    (fun z hz => (ht.projects z hz.1).trans (he z hz).symm) (by simp [hi])⟩

theorem cone_log (hh : 0 ≤ H₀) (ha : AnalyticOnNhd ℂ F (cone H₀))
    (hn : ∀ z ∈ cone H₀, F z ≠ 0) (hc : ContinuousOn Λ spine)
    (he : ∀ z ∈ cone H₀ ∩ spine, target (Λ z) = F z) :
    ∃ Z, FixedLog F Z (cone H₀) ∧ EqOn Z Λ (cone H₀ ∩ spine) := by
  classical
  rw [cheek_cover] at ha hn he ⊢
  obtain ⟨X,hX,hx⟩ := face_log (s := 1) (.inl rfl) (ha.mono subset_union_left)
    (fun z hz => hn z (Or.inl hz)) hc (fun z hz => he z ⟨Or.inl hz.1,hz.2⟩)
  obtain ⟨Y,hY,hy⟩ := face_log (s := -1) (.inr rfl) (ha.mono subset_union_right)
    (fun z hz => hn z (Or.inr hz)) hc (fun z hz => he z ⟨Or.inr hz.1,hz.2⟩)
  let Z := (cheek 1 H₀).piecewise X Y
  have hx' : EqOn Z X (cheek 1 H₀) := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hy' : EqOn Z Y (cheek (-1) H₀) := fun z hz =>
    piecewise_eq_of_notMem _ _ _ (Set.disjoint_right.mp (cheek_disjoint hh) hz)
  refine ⟨Z,⟨?_,?_⟩,?_⟩
  · rintro z (h|h)
    · exact (hX.regular _ h).congr (hx'.eventuallyEq_of_mem ((cheek_open _ _).mem_nhds h)).symm
    exact (hY.regular _ h).congr (hy'.eventuallyEq_of_mem ((cheek_open _ _).mem_nhds h)).symm
  · rintro z (h|h)
    · rw [hx' h,hX.projects _ h]
    rw [hy' h,hY.projects _ h]
  rintro z ⟨h|h,hs⟩
  · exact (hx' h).trans (hx ⟨h,hs⟩)
  exact (hy' h).trans (hy ⟨h,hs⟩)

end LeanLibrary.EscapePaths
