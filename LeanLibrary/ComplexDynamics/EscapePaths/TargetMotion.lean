module

public import LeanLibrary.ComplexDynamics.EscapePaths.FirstTurns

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

/-- Compact-open control for a moving target, before the compact
parameter set of its marked lift has been selected. -/
structure TargetMotion (E : ℕ → ℂ → Set ℂ) (q : J → ℂ) (W : ℕ → J → ℂ → ℂ) : Prop where
  cont : Continuous q
  hol : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, ∀ t, AnalyticOnNhd ℂ (W n t) K
  joint : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop,
    ContinuousOn (uncurry (W n)) (univ ×ˢ K)
  limit : ∀ K : Set ℂ, IsCompact K →
    TendstoUniformlyOn (fun n => uncurry (W n)) (q ∘ Prod.fst) atTop (univ ×ˢ K)
  out : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, ∀ t, ∀ z ∈ K, W n t z ∈ E n z

def Meets (W C : ℕ → J → ℂ → ℂ) (t s : J) : Prop :=
  ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, EqOn (W n t) (C n s) K

theorem Meets.near {t s : J} (h : Meets W C t s) (a : ℂ) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 a, W p.1 t p.2 = C p.1 s p.2 :=
  eventually_prod_iff.mpr ⟨_,h _ (isCompact_closedBall a 1),_,
    closedBall_mem_nhds _ one_pos,fun {_} hn {_} hz => hn hz⟩

theorem TargetMotion.outside (h : TargetMotion E q W) (hb : Continuous b) (hr : 0 < r) :
    Outside E b q r W := by
  have hc := disks_compact hb r
  have ht (t : J) : closedBall (b t) (2*r) ⊆ disks b r :=
    fun z hz => mem_iUnion.mpr ⟨t,hz⟩
  have hh (t : J) : closedBall (b t) r ⊆ disks b r :=
    (closedBall_subset_closedBall (by linarith)).trans (ht t)
  constructor
  · constructor
    · exact (h.hol _ hc).mono (fun _ hn t => (hn t).mono (ht t))
    · exact (h.joint _ hc).mono (fun _ hn => hn.mono fun z hz => ⟨mem_univ _,hh z.1 hz⟩)
    · exact (h.limit _ hc).mono (fun z hz => ⟨mem_univ _,ht z.1 hz⟩)
  · exact (h.out _ hc).mono (fun _ hn t z hz => hn t z (hh t hz))

def laps (W : ℕ → J → ℂ → ℂ) (n i : ℕ) (t : J) := W i (lap n t)

theorem laps_joint (ht : ContinuousOn (uncurry T) (univ ×ˢ K))
    (he : EqOn (T 0) (T 1) K) (n : ℕ) :
    ContinuousOn (uncurry (fun t => T (lap n t))) (univ ×ˢ K) := by
  have hc : Continuous (uncurry (fun z : K => fun t => T t z)) :=
    ht.comp_continuous (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      (fun z => ⟨mem_univ _,z.1.property⟩)
  have hh := tick_cont hc (fun z => he z.property)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hz : Continuous (fun z : ↥(univ ×ˢ K : Set (J × ℂ)) => (⟨z.val.2,z.property.2⟩ : K)) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  exact hh.comp (hz.prodMk (continuous_const.mul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))))

end LeanLibrary.EscapePaths
