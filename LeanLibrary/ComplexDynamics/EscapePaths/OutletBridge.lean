module

public import LeanLibrary.ComplexDynamics.EscapePaths.OutletLift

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


open TauCeti

theorem coordinates_of_path (ho : IsOpen V) (hu₀ : AnalyticOnNhd ℂ U V)
    (hi₀ : InjOn U V) (hf : Continuous f) (hm : ∀ t, f t ∈ U '' V) :
    ∃ b, Continuous b ∧ (∀ t, b t ∈ V) ∧ ∀ t, U (b t) = f t := by
  choose b hb hb' using hm
  refine ⟨b,?_,hb,hb'⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  have hn := (exists_injOn_nhds_iff_deriv_ne_zero (hu₀ _ (hb t))).mp
    ⟨V,ho.mem_nhds (hb t),hi₀⟩
  have hu := (hu₀ _ (hb t)).hasStrictDerivAt.map_nhds_eq hn
  rw [hb'] at hu
  intro S hS
  have hh : U '' (S ∩ V) ∈ 𝓝 (f t) := by
    rw [← hu]
    exact image_mem_map (inter_mem hS (ho.mem_nhds (hb t)))
  apply mem_of_superset ((hf.continuousAt (x := t)).preimage_mem_nhds hh)
  rintro t' ⟨z,hz,he⟩
  change b t' ∈ S
  exact (hi₀ hz.2 (hb t') (he.trans (hb' t').symm)) ▸ hz.1

/-- A common integer retreat realizes the specified path class between
two unrelated outgoing points. The mark at each end is exact. -/
theorem PassageCharts.bridge (h : PassageCharts F D Y U L A₀)
    (hi : InvariantArc F D q σ) (hf : Continuous f) (hV : ∀ t, f t ∈ outlet L)
    (hk : ∀ t, Y (f t) ∉ range q)
    (he : S ⊆ (range q)ᶜ) (hs : ∀ z ∈ D, F z ∈ S → z ∈ S)
    (hj : ∀ b : J → ℂ, Continuous b → target ∘ b = Y ∘ f →
        JoinedIn (target ⁻¹' S) (b 0) (b 1)) :
    ∀ᶠ n : ℕ in atTop, JoinedIn (outlet L ∩ Y ⁻¹' S) (f 0-n) (f 1-n) := by
  obtain ⟨b,gₙ,hb,hb',hg,ha⟩ := h.clock_lift hi hf hV hk
  obtain ⟨p,hp⟩ := hj _ hb hb'
  have hm := hi.cut.log_path p.continuous p.source (fun t => he (hp t))
  have hl : Tendsto (fun n => gₙ n (b 0)) atTop (𝓝 0) := by
    simpa only [ha] using h.back (f 0)
  have ht (n : ℕ) (t : J) : gₙ n (p t) ∈ S := by
    induction n with
    | zero => rw [hg.start]; exact hp t
    | succ n ih => exact hs _ (hg.inside n (hm t)) (by rw [hg.step _ _ (hm t)]; exact ih)
  obtain ⟨ε,hε,hu⟩ := h.sector
  have ha₀ : b 0 ∈ outer (range q) (b 0) := by simpa only [p.source] using hm 0
  have hd := hg.sector hi.cut h.drift ha₀ hl (range_subset_iff.mpr hm)
    (isCompact_range p.continuous) hε
  filter_upwards [hu,hd] with n hn hw
  have hy (t : J) : gₙ n (p t) ∈ Y '' outlet L := by
    obtain ⟨w,hw',hz,_⟩ := hn _ (hi.cut.complement (he (ht n t))).1 (hw _ (mem_range_self t))
    exact ⟨w,hw',hz⟩
  obtain ⟨a,hc,hx,hx'⟩ := coordinates_of_path (isOpen_lt continuous_re continuous_const)
    h.outgoing h.univalent ((hg.analytic n).continuousOn.comp_continuous p.continuous hm) hy
  refine ⟨⟨⟨a,hc⟩,h.univalent (hx 0) (outlet_sub (hV 0) _) ?_,
    h.univalent (hx 1) (outlet_sub (hV 1) _) ?_⟩,fun t => ⟨hx t,?_⟩⟩
  · rw [hx',comp_apply,p.source,ha]
  · rw [hx',comp_apply,p.target,ha]
  change Y (a t) ∈ S
  rw [hx']
  exact ht _ _

end LeanLibrary.EscapePaths
