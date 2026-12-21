module

public import LeanLibrary.ComplexDynamics.EscapePaths.Projection

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

open LeanLibrary.CriticalTransit LeanLibrary.HornCovering

variable {F g : ℂ → ℂ} {D S : Set ℂ} {v p y a c u w : ℂ} {k i j : ℕ} {r R ε τ : ℝ}

open LeanLibrary.LogarithmicRotation LeanLibrary.AbelSeam
local notation "atHeight" => Filter.comap Complex.im atTop

open LeanLibrary.TransitGreen LeanLibrary.IncomingBasin LeanLibrary.JointTransit
open LeanLibrary.HornNormalization LeanLibrary.HornContinuation LeanLibrary.HornRamification
open LeanLibrary.CuspInterior LeanLibrary.LavaursAccess

open scoped ComplexConjugate
open LeanLibrary.SectorReflection

local notation "Q" => quadraticMap (1/4)
variable {Y E : ℂ → ℂ}

open LeanLibrary.PostcriticalDisk LeanLibrary.InverseArc LeanLibrary.LavaursFibers
open LeanLibrary.TransitPullback
local notation "tip" => (-(1/2) : ℂ)

open LeanLibrary.NearParabolicFamily LeanLibrary.MarkedStrip LeanLibrary.InouShishikuraDomain LeanLibrary.QuadraticClock
variable {Z : ℂ → ℂ} {b : ℤ}

local notation "east" => Filter.comap Complex.re atTop
variable {G : ℂ → ℂ}

/-- Extension needed in (10). The domain is a full right half-plane,
so the logarithm of the returning target may cross either height axis. -/
structure RightInverse (F : ℂ → ℂ) (D : Set ℂ) (Y X : ℂ → ℂ) (c : ℂ) (r : ℝ) : Prop where
  hol : AnalyticOnNhd ℂ X (far r)
  inside : MapsTo X (far r) D
  right : ∀ z ∈ far r, F (X z) = target z
  agree : EqOn X Y (far r ∩ high 0)
  limit : Tendsto X east (𝓝 c)

theorem Inverse.right_formula (i : Inverse lower lowerDomain Y) :
    ∃ (b : ℤ) (G : ℂ → ℂ), trace (G tip) = tip ∧ deriv trace (G tip) ≠ 0 ∧
      AnalyticAt ℂ G tip ∧ (∀ᶠ z in 𝓝 tip, trace (G z) = z) ∧
      ∀ {Z}, Parametrization Qzero Z →
        ∃ r : ℝ, far r ⊆ rightSide b ∧
          RightInverse lower lowerDomain Y (mirror (turn ∘ throughTip G Z b))
            (conj (turn (G tip))) r := by
  obtain ⟨E,h,hs⟩ := i.signed
  obtain ⟨b,G,ht,hd,hg,hr,hm⟩ := h.tip_match hs
  refine ⟨b,G,ht,hd,hg,hr,?_⟩
  intro Z hZ
  obtain ⟨r,hb,hh,hq,he⟩ := hm hZ
  obtain ⟨ha,hD,hR,hE⟩ := h.project_right i hZ hb hh hq he
  have hc : flip (far r) = far r := by ext; simp [flip,far]
  have hw (z : ℂ) (hz : z ∈ far r) : conj z ∈ far r := hz
  have hl := flip_hol ha (far_open r)
  rw [hc] at hl
  refine ⟨r,hb,hl,?_,?_,?_,?_⟩
  · intro z hz
    change conj (conj ((turn ∘ throughTip G Z b) (conj z))) ∈ firstDomain
    rw [conj_conj]; exact hD (hw z hz)
  · intro z hz
    change conj (renorm (conj (conj (turn (throughTip G Z b (conj z)))))) = target z
    rw [conj_conj,hR _ (hw _ hz),mirror_rotation,angleMirror,conj_conj,target]
  · intro z hz
    have H := congrArg (conj : ℂ → ℂ) (hE (show conj z ∈ far r ∩ down from
      ⟨hw z hz.1,down_conj.mpr hz.2⟩))
    simpa only [mirror,conj_conj] using H
  · have hc' : Tendsto (conj : ℂ → ℂ) east east :=
      tendsto_comap_iff.mpr (by simpa only [Function.comp_def,conj_re] using
        (tendsto_comap : Tendsto Complex.re east atTop))
    exact continuous_conj.continuousAt.tendsto.comp
      ((turn_deriv _).continuousAt.tendsto.comp
        (hg.continuousAt.tendsto.comp ((start_east hZ b).comp hc')))

variable {X : ℂ → ℂ}

theorem RightInverse.lands (h : RightInverse F D Y X c r) : Lands Y c := by
  intro _ ε he
  obtain ⟨A,hA⟩ := east_bound (Metric.tendsto_nhds.mp h.limit ε he)
  refine ⟨max r A + 1,?_⟩
  intro z hz h1 _
  rw [← h.agree (show z ∈ far r ∩ high 0 from
    ⟨by change r < z.re; linarith [le_max_left r A],zero_lt_one.trans_le h1⟩)]
  exact hA z (by change A < z.re; linarith [le_max_right r A])

theorem first_extension (i : Inverse lower lowerDomain Y) (hl : Lands Y c) :
    ∃ (X : ℂ → ℂ) (r : ℝ), RightInverse lower lowerDomain Y X c r := by
  obtain ⟨_,_,_,_,_,_,hm⟩ := i.right_formula
  obtain ⟨_,_,_,_,_,hZ⟩ := parabolic_strip (show Qzero ∈ baseClass from Or.inl rfl)
  obtain ⟨r,_,hh⟩ := hm hZ
  rw [tendsto_nhds_unique (hl.shift_limit 0) (hh.lands.shift_limit 0)]
  exact ⟨_,r,hh⟩

end LeanLibrary.EscapePaths
