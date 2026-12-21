module

public import LeanLibrary.ComplexDynamics.EscapePaths.OriginCenter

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

theorem OriginLimit.extract_start (h : OriginLimit f₄ g S) (ho : OriginOffset f₄ c)
    (hn : v ≠ 0) (hh : ∀ᶠ n in atTop,
      OriginOverlap (f₄ n) (frozen G n ((f₄ n).angle 0)) 0 v (x n) (y n)) :
    ∃ w φ, StrictMono (φ : ℕ → ℕ) ∧ Tendsto (x ∘ φ) atTop (𝓝 w) ∧
      w ∈ outlet (-o.loss) ∧ target ((f₄ 0).direction*w+c) = v := by
  have ht : Tendsto (fun n : ℕ => (n,(0:ℂ))) atTop (nearby 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  have h₁ : ∀ᶠ n in atTop, |(x n).re| ≤ 10006*(o.steps:ℝ)+1+|o.loss| := by
    filter_upwards [hh] with n he
    exact abs_le.mpr ⟨by linarith [he.low,abs_nonneg o.loss],
      by linarith [he.gap,neg_le_abs o.loss,Nat.cast_nonneg (α := ℝ) o.steps]⟩
  have h₂ : Tendsto (fun n => target ((f₄ 0).direction*x n+(f₄ n).offset 0)) atTop (𝓝 v) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hh] with i hi
    rw [← h.orientation i,hi.input]
  have h₃ := (ho 0).comp ht
  simp only [comp_def] at h₃
  obtain ⟨w,φ,hφ,hx,he⟩ := projected_sequence (f₄ 0).sign_direction h₁ h₃ h₂ hn
  have hb : w.re ≤ -o.loss-2 := le_of_tendsto
    (continuous_re.continuousAt.tendsto.comp hx)
    ((hφ.tendsto_atTop.eventually hh).mono fun _ hv => hv.gap)
  exact ⟨w,φ,hφ,hx,show w.re < -o.loss by linarith,he⟩

theorem OriginLimit.extract_end (h : OriginLimit f₄ g S) (hv : v ∈ ball (0:ℂ) (27/8))
    (hn : v ≠ 0) (hh : ∀ᶠ n in atTop,
      OriginOverlap (f₄ n) (frozen G n ((f₄ n).angle 0)) 0 v (x n) (y n)) :
    ∃ z φ, StrictMono (φ : ℕ → ℕ) ∧ Tendsto (y ∘ φ) atTop (𝓝 z) ∧
      z ∈ EscapePaths.inlet ∧ target ((f₄ 0).direction*z) = normalizeValue g v := by
  have h₁ : ∀ᶠ n in atTop, |(y n).re| ≤ 2 := by
    filter_upwards [hh] with n he
    exact abs_le.mpr ⟨by linarith [he.band.1],he.band.2⟩
  have h₂ : Tendsto (fun n => target ((f₄ 0).direction*y n+0)) atTop
      (𝓝 (normalizeValue g v)) := by
    apply (h.core_limit hv).congr'
    filter_upwards [hh] with i hi
    rw [add_zero,← h.orientation i,hi.output]
  obtain ⟨z,φ,hφ,hy,he⟩ := projected_sequence (f₄ 0).sign_direction h₁
    (y := fun _ => 0) tendsto_const_nhds h₂ (core_ne h.based hv hn)
  have hb : 1 ≤ z.re := ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hy)
    ((hφ.tendsto_atTop.eventually hh).mono fun _ hv => hv.band.1)
  exact ⟨z,φ,hφ,hy,show 0 < z.re by linarith,by rwa [add_zero] at he⟩

theorem OriginLimit.core_reading (h : OriginLimit f₅ g S) (hf : OriginFitting f₅ G)
    (ho : OriginOffset f₅ c) (hy : OriginOutlet f₅ Y) (hu : OriginInlet f₅ U)
    (hg : RootFamily 0 F D G) (hd : compactZone ⊆ D)
    (hv : v ∈ ball (0:ℂ) (27/8)) (hn : v ≠ 0) (hh : ‖normalizeValue g v‖ < e.edge) :
    recorded F D Y U (-e.loss) (f₅ 0).direction c v (normalizeValue g v) := by
  obtain ⟨x,y,hxy⟩ := h.overlaps hf hv hn hh
  obtain ⟨w,φ,hφ,hx,hw,hv'⟩ := h.extract_start ho hn hxy
  have ha := h.along hφ.tendsto_atTop
  obtain ⟨z,ψ,hψ,hz,hz',hp⟩ := ha.extract_end (G := G ∘ φ) (x := x ∘ φ) (y := y ∘ φ)
    hv hn (hφ.tendsto_atTop.eventually hxy)
  simp only [comp_apply,h.orientation] at hp
  have hm := (hφ.comp hψ).tendsto_atTop
  have ht : Tendsto (fun n => ((φ ∘ ψ) n,(0:ℂ))) atTop (nearby 0) :=
    hm.prodMk tendsto_const_nhds
  have h₁ := (hy 0 w hw).comp
    (hm.prodMk ((tendsto_const_nhds (x := (0:ℂ))).prodMk_nhds (hx.comp hψ.tendsto_atTop)))
  have h₂ := (hu 0 z hz').comp
    (hm.prodMk ((tendsto_const_nhds (x := (0:ℂ))).prodMk_nhds hz))
  have h₃ := (Origin.angle_zero h.large 0).comp ht
  simp only [comp_def] at h₁ h₂ h₃
  refine ⟨w,hw,z,hz',e.time+1,hv'.symm,?_,hp.symm⟩
  apply hg.history isClosed_closedBall hd hm h₃ h₁ h₂
  exact (hm.eventually hxy).mono fun _ hb => hb.path

theorem OriginLimit.near_reading (h : OriginLimit f₅ g S) (hf : OriginFitting f₅ G)
    (ho : OriginOffset f₅ c) (hy : OriginOutlet f₅ Y) (hu : OriginInlet f₅ U)
    (hg : RootFamily 0 F D G) (hd : compactZone ⊆ D) :
    filledDomain F D Y U (-e.loss) (f₅ 0).direction c ∈ 𝓝 0 := by
  have hh : AnalyticAt ℂ (normalizeValue g) 0 :=
    ((h.based.analytic _ (h.based.contains (by simp : criticalValue*0 ∈ ball (0:ℂ) (1/2)))).comp
      (f := fun z : ℂ => criticalValue*z) (analyticAt_const.fun_mul analyticAt_id)).div_const
  have ht := hh.continuousAt.tendsto.norm
  rw [norm_value_zero h.based,norm_zero] at ht
  apply eventually_mem_set.mp
  filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 27/8),
    ht.eventually (gt_mem_nhds e.edge_pos)] with v hv hh'
  rcases eq_or_ne v 0 with rfl|hn
  · exact Or.inl rfl
  exact Or.inr ⟨_,h.core_reading hf ho hy hu hg hd hv hn hh'⟩

end LeanLibrary.EscapePaths
