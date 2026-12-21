module

public import LeanLibrary.ComplexDynamics.EscapePaths.LoopTube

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


/-- Local convergence in the two variables at bounded elapsed time. -/
def EdgeLimit (a : ℂ) (P : ℕ → ℝ → ℂ → ℂ) (f : ℝ → ℂ) :=
  ∀ x : ℝ, 0 ≤ x → Tendsto (fun p : ℕ × ℂ × ℝ => P p.1 p.2.2 p.2.1)
    (atTop ×ˢ 𝓝 (a,x)) (𝓝 (f x))

variable {T₁ : ℕ → ℝ → ℂ → ℂ} {f₁' : ℝ → ℂ} {length : ℕ → ℝ}

theorem EdgeLimit.fixed (h : EdgeLimit a T₁ f₁') (hx : 0 ≤ x₀) :
    Tendsto (fun p : ℕ × ℂ => T₁ p.1 x₀ p.2) (nearby a) (𝓝 (f₁' x₀)) :=
  (h x₀ hx).comp (show Tendsto (fun p : ℕ × ℂ => (p.1,p.2,x₀)) (nearby a)
    (atTop ×ˢ 𝓝 (a,x₀)) from tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds))

theorem EdgeLimit.uniform (h : EdgeLimit a T₁ f₁') (hc : ContinuousOn f₁' (Ici 0))
    (M : ℝ) (he : 0 < ε) : ∀ᶠ p in nearby a, ∀ x ∈ Icc 0 M, ‖T₁ p.1 x p.2 - f₁' x‖ ≤ ε := by
  have hh (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun p : ℕ × ℂ × ℝ => f₁' (max 0 p.2.2))
      (atTop ×ˢ 𝓝 (a,x)) (𝓝 (f₁' x)) := by
    have hu : Tendsto (fun p : ℕ × ℂ × ℝ => max 0 p.2.2)
        (atTop ×ˢ 𝓝 (a,x)) (𝓝 x) := by
      simpa only [max_eq_right hx,comp_apply] using
        (tendsto_const_nhds (x := (0:ℝ))).max
          (continuousAt_snd.tendsto.comp (show Tendsto Prod.snd
            ((atTop : Filter ℕ) ×ˢ 𝓝 (a,x)) (𝓝 (a,x)) from tendsto_snd))
    exact (hc x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu,Eventually.of_forall fun _ => le_max_left ..⟩)
  suffices hh' : ∀ᶠ p in nearby a, ∀ x ∈ Icc 0 M,
      ‖T₁ p.1 x p.2 - f₁' (max 0 x)‖ ≤ ε by
    filter_upwards [hh'] with p hp x hx
    simpa only [max_eq_right hx.1] using hp x hx
  refine near_compact (a := a) isCompact_Icc
    (P := fun p => ‖T₁ p.1 p.2.2 p.2.1 - f₁' (max 0 p.2.2)‖ ≤ ε) ?_
  intro x hx
  have ht := ((h _ hx.1).sub (hh _ hx.1)).norm
  rw [sub_self,norm_zero] at ht
  exact ht.eventually (ge_mem_nhds he)

theorem EdgeLimit.tail (h : EdgeLimit a T₁ f₁') (hl : Tendsto length atTop atTop)
    (hm : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ p in nearby a, ∀ x ∈ Icc M (length p.1-M),
      ‖T₁ p.1 x p.2 - v‖ ≤ ε) :
    Tendsto f₁' atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨M,hh⟩ := hm _ (half_pos he)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 0] with x hx hx'
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (le_of_tendsto ((h.fixed hx').sub_const v).norm ?_) (half_lt_self he)
  filter_upwards [hh,tendsto_fst.eventually (hl.eventually (eventually_ge_atTop (x+M)))]
    with p hp ht using hp x ⟨hx,le_sub_iff_add_le.mpr ht⟩


/-- Joint convergence already forces a continuous endpoint profile. -/
theorem EdgeLimit.cont (h : EdgeLimit a T₁ f₁') : ContinuousOn f₁' (Ici 0) := by
  intro x hx
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨A,hA,B,hB,hAB⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (h x hx) _ (half_pos he))
  have hb : ∀ᶠ y in 𝓝[Ici 0] x, B (a,y) := by
    have hh : Tendsto (fun y : ℝ => (a,y)) (𝓝[Ici 0] x) (𝓝 (a,x)) :=
      tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
    exact hh.eventually hB
  filter_upwards [hb,self_mem_nhdsWithin] with y hy hy'
  have hc : Tendsto (fun n : ℕ => (n,a)) atTop (nearby a) :=
    tendsto_id.prodMk tendsto_const_nhds
  refine lt_of_le_of_lt (le_of_tendsto (((h.fixed hy').comp hc).dist
    (tendsto_const_nhds (x := f₁' x))) ?_) (half_lt_self he)
  filter_upwards [hA] with n hn using (hAB hn hy).le


theorem LongTrack.of_edges {f₂' : ℝ → ℂ}
    (hl : Tendsto length atTop atTop) (hf : EdgeLimit a T₁ f₁')
    (hg : EdgeLimit a (fun n x => T₁ n (length n-x)) f₂')
    (hm : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ p in nearby a, ∀ x ∈ Icc M (length p.1-M),
      ‖T₁ p.1 x p.2 - v‖ ≤ ε) :
    LongTrack a v length T₁ f₁' f₂' := by
  refine ⟨hl,hf.tail hl hm,hg.tail hl ?_,fun M _ _ he => hf.uniform hf.cont M he,
    fun M _ _ he => hg.uniform hg.cont M he,hm⟩
  intro ε he
  obtain ⟨M,hh⟩ := hm _ he
  exact ⟨M,hh.mono fun p hp x hx => hp _ ⟨by linarith [hx.2],by linarith [hx.1]⟩⟩

end LeanLibrary.EscapePaths
