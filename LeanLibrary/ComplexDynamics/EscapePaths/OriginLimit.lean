module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginDisk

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


theorem Origin.growing (hf : Divergent (fun n => (f₄ n).child.toFrame)) :
    Tendsto (fun n => (f₄ n).width) atTop atTop := by
  simp only [Origin.width,Origin.absolute]
  exact (tendsto_natCast_atTop_atTop.comp (hf 0 (by decide))).atTop_div_const (by norm_num)

theorem Origin.room (hf : Divergent (fun n => (f₄ n).child.toFrame)) :
    ∀ᶠ n in atTop, (f₄ n).Room :=
  ((Origin.growing hf).eventually (eventually_gt_atTop 0)).and
    ((Origin.growing hf).eventually (eventually_gt_atTop (o.radius/2)⁻¹))

theorem Origin.Room.local_analytic (h : u₁.Room) :
    AnalyticOnNhd ℂ (uncurry u₁.localMap) (ball 0 u₁.width ×ˢ ball 0 (27/8)) := by
  rintro ⟨t,z⟩ htz
  have hh : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1,criticalValue*p.2)) (t,z) :=
    analyticAt_fst.prod (analyticAt_const.fun_mul analyticAt_snd)
  have he := (h.analytic (t,criticalValue*z) ⟨htz.1,scale_small (mem_ball_zero_iff.mp htz.2)⟩).comp
    (f := fun p : ℂ × ℂ => (p.1,criticalValue*p.2)) hh
  have ht : AnalyticAt ℂ (turn ∘ (Prod.fst : ℂ × ℂ → ℂ)) (t,z) :=
    (turn_jet.1 _ (mem_univ _)).comp analyticAt_fst
  exact ht.fun_mul he.div_const

/-- After removal of the marked multiplier, the phase variation on
the fixed dynamical disk costs one inverse final denominator. -/
theorem Origin.Room.variation (h : u₁.Room) (ht : t ∈ ball (0:ℂ) u₁.width)
    (hz : z ∈ ball (0:ℂ) (1/2)) :
    dist (u₁.baseMap t z) (u₁.baseMap 0 z) ≤ 1296 / u₁.width * ‖t‖ := by
  let g (t) := u₁.baseMap t z
  have hd : AnalyticOnNhd ℂ g (ball 0 u₁.width) := by
    intro w hw
    have hg : AnalyticAt ℂ (fun p : ℂ => (p,z)) w := analyticAt_id.prod analyticAt_const
    exact (h.analytic (w,z) ⟨hw,hz⟩).comp (f := fun p => (p,z)) hg
  have hb (w) (hw : w ∈ ball (0:ℂ) u₁.width) : ‖g w‖ ≤ 648 :=
    (base_data (h.valid hw).based.base).bounded z hz
  have hm : MapsTo g (ball 0 u₁.width) (closedBall (g 0) 1296) := by
    intro w hw
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb w hw,hb 0 (mem_ball_self h.1)])
  simpa only [dist_zero_right,g] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hm ht

theorem Origin.Room.normalized (h : u₁.Room) (ht : t ∈ ball (0:ℂ) u₁.width)
    (hz : ‖z‖ < 27/8) :
    ‖u₁.localMap t z / turn t - u₁.localMap 0 z‖ ≤ 34992 * ‖t‖ / (|(u₁.digit:ℝ)|) := by
  have hv := h.variation ht (scale_small hz)
  have hn : turn t ≠ 0 := Complex.exp_ne_zero _
  rw [localMap,mul_div_cancel_left₀ _ hn,localMap,turn_jet.2.1,one_mul,← sub_div,norm_div,
    show ‖criticalValue‖ = 4/27 by norm_num [criticalValue]]
  rw [dist_eq_norm,width] at hv
  exact (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 4/27)).trans_eq (by ring)

def Origin.localAction (u : Origin o) : ℂ × ℂ → ℂ := uncurry u.localMap

local notation "samples" => fun t z : ℂ => SProd.sprod (atTop : Filter ℕ) (𝓝 (t,z))

theorem Origin.local_range (hf : Divergent (fun n => (f₄ n).child.toFrame))
    (t : ℂ) (hz : z ∈ ball (0:ℂ) (27/8)) :
    ∀ᶠ p in samples t z, (f₄ p.1).Room ∧ p.2.1 ∈ ball (0:ℂ) (f₄ p.1).width ∧
      p.2.2 ∈ ball (0:ℂ) (27/8) := by
  have ht : (t,z) ∈ ball (0:ℂ) (‖t‖+1) ×ˢ ball (0:ℂ) (27/8) :=
    ⟨mem_ball_zero_iff.mpr (by linarith),hz⟩
  filter_upwards [tendsto_fst.eventually (Origin.room hf),
    tendsto_fst.eventually ((Origin.growing hf).eventually (eventually_ge_atTop (‖t‖+1))),
    tendsto_snd.eventually ((isOpen_ball.prod isOpen_ball).eventually_mem ht)]
      with p hp hu hv using ⟨hp,ball_subset_ball hu hv.1,hv.2⟩

theorem Origin.valid_reads (hf : Divergent (fun n => (f₄ n).child.toFrame))
    (t : ℂ) (hz : z ∈ ball (0:ℂ) (27/8)) :
    ∀ᶠ p in samples t z, p.2.2 ∈ (f₄ p.1).escapingSet p.2.1 ↔
      (f₄ p.1).localAction p.2 ∈ (f₄ p.1).escapingSet p.2.1 := by
  filter_upwards [Origin.local_range hf t hz] with p hp
  have h := hp.1.valid hp.2.1
  exact h.local_read (h.disk (mem_ball_zero_iff.mp hp.2.2))

theorem Origin.independent (hf : Divergent (fun n => (f₄ n).child.toFrame))
    (t : ℂ) (hz : z ∈ ball (0:ℂ) (27/8)) :
    Tendsto (fun p : ℕ × ℂ × ℂ =>
      (f₄ p.1).localAction p.2 / turn p.2.1 - (f₄ p.1).localMap 0 p.2.2) (samples t z) (𝓝 0) := by
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.1) (samples t z) (𝓝 t) :=
    continuous_fst.continuousAt.tendsto.comp tendsto_snd
  have hq : Tendsto (fun p : ℕ × ℂ × ℂ => |((f₄ p.1).digit:ℝ)|) (samples t z) atTop := by
    simp only [Origin.absolute]
    exact (tendsto_natCast_atTop_atTop.comp (hf 0 (by decide : 0 ≤ 1))).comp tendsto_fst
  apply squeeze_zero_norm' _ (((tendsto_const_nhds (x := (34992:ℝ))).mul ht.norm).div_atTop hq)
  filter_upwards [Origin.local_range hf t hz] with p hp using
    hp.1.normalized hp.2.1 (mem_ball_zero_iff.mp hp.2.2)

theorem Origin.family_of_zero (hf : Divergent (fun n => (f₄ n).child.toFrame))
    (h : ∀ z ∈ ball (0:ℂ) (27/8), Tendsto (fun p : ℕ × ℂ => (f₄ p.1).localMap 0 p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (F z))) :
    Family F (ball 0 (27/8)) (fun n => (f₄ n).localAction) := by
  constructor
  · intro t z hz
    filter_upwards [Origin.local_range hf t hz] with p hp using hp.1.local_analytic p.2 hp.2
  intro t z hz
  have ht : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.1) (samples t z) (𝓝 t) :=
    continuous_fst.continuousAt.tendsto.comp tendsto_snd
  have hv : Tendsto (fun p : ℕ × ℂ × ℂ => p.2.2) (samples t z) (𝓝 z) :=
    continuous_snd.continuousAt.tendsto.comp tendsto_snd
  have hs := (h z hz).comp (tendsto_fst.prodMk hv)
  have he := ((turn_deriv t).continuousAt.tendsto.comp ht).mul
    ((Origin.independent hf t hz).add hs)
  rw [zero_add] at he
  apply he.congr'
  filter_upwards with p
  dsimp only [comp_apply,uncurry]
  rw [sub_add_cancel,mul_div_cancel₀ _ (show turn p.2.1 ≠ 0 from Complex.exp_ne_zero _)]

theorem Origin.local_limit (hf : Divergent (fun n => (f₄ n).child.toFrame)) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ) (S : Set ℂ), StrictMono φ ∧ Based g S ∧
      (∀ z ∈ S, AnalyticMotion.Moves (fun n => (f₄ (φ n)).baseMap 0) g z) ∧
      Family (normalizeValue g) (ball 0 (27/8)) (fun n => (f₄ (φ n)).localAction) := by
  obtain ⟨ψ,hψ,hp⟩ := extraction_of_frequently_atTop (Origin.room hf).frequently
  have hb (n) := ((hp n).valid (mem_ball_self (hp n).1)).based
  obtain ⟨φ,g,S,M,hφ,hg,h⟩ := BaseLimit.subsequence
    (tendsto_const_nhds (x := (0:ℂ)) (f := (atTop : Filter ℕ))) hb
  have hm (z) (hz : z ∈ S) :
      AnalyticMotion.Moves (fun n => (f₄ ((ψ ∘ φ) n)).baseMap 0) g z := by
    have he (f : ℂ → ℂ) : twist f 1 = f := by ext z : 1; simp [twist]
    simpa only [turn_jet.2.1,he,comp_apply] using SourceMotion.moving_map h hz
  have hi := hψ.comp hφ
  refine ⟨ψ ∘ φ,g,S,hi,hg,hm,?_⟩
  apply Origin.family_of_zero (f₄ := f₄ ∘ (ψ ∘ φ)) (hf.along hi.tendsto_atTop)
  intro z hz
  have hx := (hm _ (hg.contains (scale_small (mem_ball_zero_iff.mp hz)))).limit
  have hh : Tendsto (fun p : ℕ × ℂ => (p.1,criticalValue*p.2)) (atTop ×ˢ 𝓝 z)
      (AnalyticMotion.along (criticalValue*z)) :=
    tendsto_fst.prodMk (tendsto_const_nhds.mul tendsto_snd)
  unfold AnalyticMotion.Joint at hx
  simpa only [localMap,turn_jet.2.1,one_mul,normalizeValue,comp_def] using
    (hx.comp hh).div_const criticalValue

structure OriginLimit (f : ℕ → Origin o) (g : ℂ → ℂ) (S : Set ℂ) : Prop where
  large : Divergent (fun n => (f n).child.toFrame)
  signs : SameSigns (fun n => (f n).child.toFrame)
  based : Based g S
  base : ∀ z ∈ S, AnalyticMotion.Moves (fun n => (f n).baseMap 0) g z
  family : Family (normalizeValue g) (ball 0 (27/8)) (fun n => (f n).localAction)

theorem OriginLimit.along (h : OriginLimit f₄ g S) (hp : Tendsto φ atTop atTop) :
    OriginLimit (f₄ ∘ φ) g S := by
  refine ⟨h.large.along hp,fun n i hi => (h.signs _ i hi).trans (h.signs _ i hi).symm,
    h.based,fun z hz => (h.base z hz).subsequence hp,?_⟩
  apply Origin.family_of_zero (f₄ := f₄ ∘ φ) (h.large.along hp)
  intro z hz
  have he : Tendsto (fun p : ℕ × ℂ => (φ p.1,(0:ℂ),p.2)) (atTop ×ˢ 𝓝 z)
      (atTop ×ˢ 𝓝 ((0:ℂ),z)) :=
    (hp.comp tendsto_fst).prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  have ht := (h.family.limit 0 z hz).comp he
  rw [turn_jet.2.1,one_mul] at ht
  exact ht

end LeanLibrary.EscapePaths
