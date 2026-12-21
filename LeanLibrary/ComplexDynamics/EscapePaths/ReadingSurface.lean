module

public import LeanLibrary.ComplexDynamics.EscapePaths.ReadingPatch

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


structure PanelMap (H : ℂ → ℂ) (V : Set ℂ) (g : ℂ → ℂ) : Prop where
  op : IsOpen V
  at_zero : (0:ℂ) ∈ V
  analytic : AnalyticOnNhd ℂ H V
  seed : H =ᶠ[𝓝 0] normalizeValue g
  zero : H 0 = 0
  nonzero : ∀ v ∈ V, v ≠ 0 → H v ≠ 0

theorem ReadingMotion.surface (h : ReadingMotion f₂ G F D Y U c)
    (hc : StageLimit f₂ g S) (hf : Fitting f₂ G)
    (ho : OffsetLimit f₂ c) (hy : OutletLimit f₂ Y) (hu : InletLimit f₂ U)
    (hg : RootFamily 0 F D G) (hd : compactZone ⊆ D)
    (hop : IsOpen D) (ha : AnalyticOnNhd ℂ F D)
    (hy' : AnalyticOnNhd ℂ Y (outlet (-e.loss))) (hu' : AnalyticOnNhd ℂ U inlet)
    (hi : InjOn U inlet) :
    PanelMap (readMap F D Y U (-e.loss) (f₂ 0).direction c)
      (filledDomain F D Y U (-e.loss) (f₂ 0).direction c) g := by
  have hh : AnalyticAt ℂ (normalizeValue g) 0 :=
    ((hc.based.analytic _ (hc.based.contains (by simp : criticalValue*0 ∈ ball (0:ℂ) (1/2)))).comp
      (f := fun z : ℂ => criticalValue*z) (analyticAt_const.fun_mul analyticAt_id)).div_const
  have h₀ : readMap F D Y U (-e.loss) (f₂ 0).direction c =ᶠ[𝓝 0] normalizeValue g := by
    have ht := hh.continuousAt.tendsto.norm
    rw [norm_value_zero hc.based,norm_zero] at ht
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 27/8),
      ht.eventually (gt_mem_nhds e.edge_pos)] with v hv h'
    rcases eq_or_ne v 0 with rfl|hn
    · rw [read_zero,norm_value_zero hc.based]
    exact h.single (hc.core_reading hf ho hy hu hg hd hv hn h')
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,Or.inl rfl,?_,h₀,read_zero ..,?_⟩
  · intro v hv
    rcases hv with rfl|hv
    · exact hc.near_reading hf ho hy hu hg hd
    obtain ⟨_,_,_,hp⟩ := (recorded.spec hv).patch (f₂ 0).sq hop ha hy' hu' hi
    exact eventually_mem_set.mp (hp.mono fun _ hr => Or.inr ⟨_,hr⟩)
  · intro v hv
    rcases hv with rfl|hv
    · exact hh.congr h₀.symm
    obtain ⟨_,hb,_,hp⟩ := (recorded.spec hv).patch (f₂ 0).sq hop ha hy' hu' hi
    exact hb.congr (hp.mono fun _ hr => (h.single hr).symm)
  intro v hv hn
  exact (recorded.spec ((mem_insert_iff.mp hv).resolve_left hn)).ne.2

end LeanLibrary.EscapePaths
