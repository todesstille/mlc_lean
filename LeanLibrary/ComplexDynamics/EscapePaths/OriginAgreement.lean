module

public import LeanLibrary.ComplexDynamics.EscapePaths.FirstMap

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

theorem OriginLimit.local_joint (h : OriginLimit f₄ g S) {T : ℕ → ℂ}
    (ht : Tendsto T atTop (𝓝 a)) (hz : z ∈ ball (0:ℂ) (1/2)) :
    Joint (fun n => (f₄ n).baseMap (T n)) z (g z) := by
  have hb := h.base _ (h.based.contains hz)
  have hw := (Origin.growing h.large).comp (index_limit (x := z))
  have hm := ht.comp (index_limit (x := z))
  have hv := ((tendsto_const_nhds (x := (1296:ℝ))).div_atTop hw).mul hm.norm
  rw [zero_mul] at hv
  have hx : Tendsto (fun p : ℕ × ℂ => (f₄ p.1).baseMap (T p.1) p.2 -
      (f₄ p.1).baseMap 0 p.2) (AnalyticMotion.along z) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [index_limit.eventually (Origin.room h.large),
      hw.eventually (eventually_ge_atTop (‖a‖+1)),
      hm.norm.eventually (gt_mem_nhds (lt_add_one _)),
      point_limit.eventually (isOpen_ball.eventually_mem hz)] with p hr hu ht' hz'
    rw [← dist_eq_norm]
    exact hr.variation (mem_ball_zero_iff.mpr (lt_of_lt_of_le ht' hu)) hz'
  simpa only [Joint,sub_add_cancel,zero_add] using hx.add hb.limit

theorem OriginLimit.rotated (h : OriginLimit f₄ g S) (ht : Tendsto a₀ atTop (𝓝 0))
    (a : ℂ) (hz : z ∈ ball (0:ℂ) (1/2)) :
    Joint (changes (fun n => (f₄ n).baseMap (a + a₀ n)) a₀) z (g z) := by
  have hu := ((turn_deriv 0).continuousAt.tendsto.comp ht).comp (index_limit (x := z))
  rw [turn_jet.2.1] at hu
  have he := hu.mul (point_limit (x := z))
  rw [one_mul] at he
  exact (h.local_joint ((tendsto_const_nhds (x := a)).add ht) hz).eval
    (u := Prod.fst) index_limit he

theorem OriginLimit.matching (h : OriginLimit f₄ g S) (s : Sheet F D) (b : Family F D G)
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 ((0:ℂ),(0:ℂ)),
      G p.1 p.2 = (f₄ p.1).localAction p.2) : F =ᶠ[𝓝 0] normalizeValue g := by
  obtain ⟨_,ha,_,hb,hu⟩ := eventually_prod_iff.mp he
  have hv := (continuous_const.prodMk continuous_id).continuousAt.tendsto
    (x := (0:ℂ)) (f := fun z : ℂ => ((0:ℂ),z))
  filter_upwards [s.op.eventually_mem s.inside,
    isOpen_ball.eventually_mem (mem_ball_self (x := (0:ℂ)) (by norm_num : (0:ℝ) < 27/8)),
    hv.eventually hb] with z hz hz' hw
  have hv' : Tendsto (fun n : ℕ => (n,(0:ℂ),z)) atTop (atTop ×ˢ 𝓝 ((0:ℂ),z)) :=
    tendsto_id.prodMk tendsto_const_nhds
  have hx := tendsto_nhds_unique_of_eventuallyEq ((b.limit 0 z hz).comp hv')
    ((h.family.limit 0 z hz').comp hv') (ha.mono fun _ hn => hu hn hw)
  simpa only [turn_jet.2.1,one_mul] using hx

theorem OriginLimit.disk (h : OriginLimit f₄ g S) (s : Sheet F D) (d : DisksAt F D 1)
    (b : Family F D G)
    (he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 ((0:ℂ),(0:ℂ)), G p.1 p.2 = (f₄ p.1).localAction p.2) :
    ball (0:ℂ) (27/8) ⊆ D ∧ EqOn F (normalizeValue g) (ball 0 (27/8)) :=
  s.contains_disk d h.based (h.matching s b he)

theorem OriginLimit.agreement (h : OriginLimit f₄ g S) (s : Sheet F D) (d : DisksAt F D 1)
    (b : Family F D G) (he : OriginMatches f₄ G) (hL : 0 ≤ L) (hr : 0 ≤ r) (hr' : r < 27/8) :
    ∀ᶠ n in atTop, EqOn (G n) (f₄ n).localAction
      (closedBall (0:ℂ) L ×ˢ closedBall (0:ℂ) r) := by
  let M := closedBall (0:ℂ) L ×ˢ closedBall (0:ℂ) r
  have hc : IsCompact M := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hd := (h.disk s d b he).1
  have hm : ∀ᶠ n in atTop, ∀ z ∈ M, AnalyticAt ℂ (G n) z ∧ AnalyticAt ℂ (f₄ n).localAction z := by
    refine on_compact (P := fun p => AnalyticAt ℂ (G p.1) p.2 ∧
      AnalyticAt ℂ (f₄ p.1).localAction p.2) hc ?_
    rintro ⟨t,z⟩ hz
    have hu := closedBall_subset_ball hr' hz.2
    exact (b.analytic t z (hd hu)).and (h.family.analytic t z hu)
  obtain ⟨_,ha,_,hb,hu⟩ := eventually_prod_iff.mp he
  filter_upwards [hm,ha] with n hn ht
  have hs : IsPreconnected M :=
    ((convex_closedBall (0:ℂ) L).prod (convex_closedBall (0:ℂ) r)).isPreconnected
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z hz => (hn z hz).1) (fun z hz => (hn z hz).2) hs
    (show ((0:ℂ),(0:ℂ)) ∈ M from ⟨mem_closedBall_self hL,mem_closedBall_self hr⟩)
    ((eventually_mem_set.mpr hb).mono fun _ hx => hu ht hx)

theorem OriginLimit.agree_near (h : OriginLimit f₄ g S) (s : Sheet F D) (d : DisksAt F D 1)
    (b : Family F D G) (he : OriginMatches f₄ G) (t : ℂ) (hz : z ∈ ball (0:ℂ) (27/8)) :
    ∀ᶠ u in (atTop : Filter ℕ) ×ˢ 𝓝 (t,z), G u.1 u.2 = (f₄ u.1).localAction u.2 := by
  obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball_zero_iff.mp hz)
  have ht := closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr
    (lt_add_one ‖t‖) : t ∈ ball (0:ℂ) _)
  have hx := closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hr : z ∈ ball (0:ℂ) _)
  filter_upwards [tendsto_fst.eventually (h.agreement s d b he
    (by positivity : 0 ≤ ‖t‖+1) ((norm_nonneg _).trans hr.le) hr'),
    tendsto_snd.eventually (eventually_mem_set.mpr (prod_mem_nhds ht hx))]
      with u hu hv using hu hv

theorem OriginLimit.child_germ (h : OriginLimit f₄ g S) :
    ParentGerm (fun n => (f₄ n).child) g := by
  intro φ hφ A ha z hz
  have he := (h.along hφ).rotated ha 0 hz
  simpa only [zero_add,comp_apply,(Origin.identify _).1] using he

theorem Origin.child_action (f : Origin o) : f.child.parentMap = f.localAction := f.action

end LeanLibrary.EscapePaths
