module

public import LeanLibrary.ComplexDynamics.EscapePaths.VitaliMotion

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


theorem compact_bridge (ho : IsOpen V) (hc : Convex ℝ V) (hw : w ∈ V) (hz : z ∈ V) :
    ∃ K ⊆ V, IsCompact K ∧ IsPreconnected K ∧ w ∈ K ∧ K ∈ 𝓝 z := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  have hk : IsCompact (segment ℝ w z) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact ⟨segment ℝ w z ∪ closedBall z r,union_subset (hc.segment_subset hw hz) hb,
    hk.union (isCompact_closedBall _ _),
    (convex_segment w z).isPreconnected.union z (right_mem_segment ..)
      (mem_closedBall_self hr.le) (convex_closedBall z r).isPreconnected,
    Or.inl (left_mem_segment ..),mem_of_superset (closedBall_mem_nhds _ hr) subset_union_right⟩

theorem fiber_germ (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w),
    Yₙ p.1 p.2 = Wₙ p.1 p.2) :
    ∀ᶠ p in nearby a, frozen Yₙ p.1 p.2 =ᶠ[𝓝 w] frozen Wₙ p.1 p.2 := by
  rw [nhds_prod_eq] at he
  obtain ⟨A,hA,B,hB,h⟩ := eventually_prod_iff.mp he
  obtain ⟨U,hU,V,hV,h'⟩ := eventually_prod_iff.mp (show ∀ᶠ p in 𝓝 a ×ˢ 𝓝 w, B p from hB)
  filter_upwards [tendsto_fst.eventually hA,tendsto_snd.eventually hU] with p hp ht
  filter_upwards [hV] with y hy
  exact h hp (h' ht hy)

theorem continue_fibers (ho : IsOpen V) (hc : Convex ℝ V) (hw : w ∈ V) (hz : z ∈ V)
    (hh : ∀ x ∈ V, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,x),
      AnalyticAt ℂ (frozen Yₙ p.1 p.2.1) p.2.2 ∧ AnalyticAt ℂ (frozen Wₙ p.1 p.2.1) p.2.2)
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,w), Yₙ p.1 p.2 = Wₙ p.1 p.2) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (a,z), Yₙ p.1 p.2 = Wₙ p.1 p.2 := by
  obtain ⟨K,hK,hk,hc',hw',hz'⟩ := compact_bridge ho hc hw hz
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => (p.1,p.2.1))
      (atTop ×ˢ 𝓝 (a,z)) (nearby a) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have hd := near_compact (a := a) hk (P := fun p =>
    AnalyticAt ℂ (frozen Yₙ p.1 p.2.1) p.2.2 ∧ AnalyticAt ℂ (frozen Wₙ p.1 p.2.1) p.2.2)
    (fun x hx => hh x (hK hx))
  have hv : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2)
      (atTop ×ˢ 𝓝 (a,z)) (𝓝 z) := continuousAt_snd.tendsto.comp tendsto_snd
  filter_upwards [ht.eventually hd,ht.eventually (fiber_germ he),hv hz'] with p hp ha hx
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun x hy => (hp x hy).1) (fun x hy => (hp x hy).2) hc' hw' ha hx

end LeanLibrary.EscapePaths
