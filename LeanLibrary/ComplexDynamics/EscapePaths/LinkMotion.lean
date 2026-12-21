module

public import LeanLibrary.ComplexDynamics.EscapePaths.LinkData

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

variable {P₁ : ℕ → ℂ × ℂ → Prop}

variable {Λₙ : ℕ → ℂ × ℂ → ℂ} {Xₙ : ℕ → ℂ → ℂ → ℂ}

variable {M₂ : ℝ} {S₁ : Set ℂ}

local notation "east" => Filter.comap Complex.re atTop

variable {B₂ : ℕ → ℂ → ℂ}


structure LinkMotion (F : ℂ → ℂ) (D : Set ℂ) (G : ℕ → ℂ × ℂ → ℂ)
    (E : ℕ → ℂ → Set ℂ) (W : ℕ → J → ℂ → ℂ) (Y : ℂ → ℂ)
    (L : ℝ) (v u : ℂ) (k l : ℕ) (f : J → ℂ) (H : ℕ → J → ℂ → ℂ) : Prop where
  cont : Continuous f
  inside : ∀ t, f t ∈ outlet L
  transient_at : ∀ t, Y (f t) ∈ transient F D
  start : f 0 = v
  stop : f 1 = u
  path : NearPath 0 (Y ∘ f) H
  outer : ∀ᶠ p in nearby 0, ∀ t, H p.1 t p.2 ∈ E p.1 p.2
  left : RealHistory 0 G (Y v) k (tipOf H 0) (tipOf W 0)
  right : RealHistory 0 G (Y u) l (tipOf H 1) (tipOf W 0)

theorem PassageCharts.move_bridge (h : PassageCharts F D Y U L A₀)
    (hd : LinkData F D G E b W q σ) (hf : Continuous f) (hV : ∀ t, f t ∈ outlet L)
    (hk : ∀ t, Y (f t) ∉ range q)
    (hv : History F D (Y (f 0)) (target (b 0)) k)
    (hu : History F D (Y (f 1)) (target (b 0)) l) :
    ∀ᶠ n : ℕ in atTop, ∃ a H, LinkMotion F D G E W Y L (f 0-n) (f 1-n) (k+n) (l+n) a H := by
  obtain ⟨q',gₙ,hb,hb',hg,ha⟩ := h.clock_lift hd.arc hf hV hk
  have he (t : J) : target (q' t) = Y (f t) := congrFun hb' t
  rw [← he] at hv hu
  obtain ⟨x,y,hx,hy,P,C,hP,hC,ht,h₀,h₁,ho⟩ := hd.connect hv hu
  have hi := hd.arc
  have hm := hi.cut.log_path hP h₀ (fun t => hi.exterior.contains_transient (ht t))
  have hl : Tendsto (fun n => gₙ n (q' 0)) atTop (𝓝 0) := by
    simpa only [ha] using h.back (f 0)
  have he' (n : ℕ) (t : J) : gₙ n (P t) ∈ transient F D := by
    induction n with
    | zero => rw [hg.start]; exact ht t
    | succ n ih =>
      exact (transient_back F D).back _ (hg.inside n (hm t))
        (by rw [hg.step _ _ (hm t)]; exact ih)
  obtain ⟨ε,hε,hs⟩ := h.sector
  have ha₀ : q' 0 ∈ outer (range q) (q' 0) := by simpa only [h₀] using hm 0
  have hc := hg.sector hi.cut h.drift ha₀ hl (range_subset_iff.mpr hm) (isCompact_range hP) hε
  filter_upwards [hs,hc] with n hn hw
  have hY (t : J) : gₙ n (P t) ∈ Y '' outlet L := by
    obtain ⟨w,hw',hz,_⟩ := hn _ (hd.regular (he' n t)).1 (hw _ (mem_range_self t))
    exact ⟨w,hw',hz⟩
  obtain ⟨a,ha',hm',heq⟩ := coordinates_of_path (outlet_open _) h.outgoing h.univalent
    ((hg.analytic n).continuousOn.comp_continuous hP hm) hY
  obtain ⟨H,hH,hh⟩ := hg.motion hd.sheet hi.cut hd.family hd.reads hP hm hC
    (ho.mono fun _ hh => hh.2.2) n
  have hu₀ : a 0 = f 0 - n := h.univalent (hm' 0) (outlet_sub (hV 0) _)
    (by rw [heq,comp_apply,h₀,ha])
  have hu₁ : a 1 = f 1 - n := h.univalent (hm' 1) (outlet_sub (hV 1) _)
    (by rw [heq,comp_apply,h₁,ha])
  rw [← (show Y ∘ a = gₙ n ∘ P from funext heq)] at hH
  refine ⟨a,H,ha',hm',fun t => (heq t).symm ▸ he' n t,hu₀,hu₁,hH,
    hh.mono fun _ hp t => (hp t).2.1,hx.more ?_ ?_,hy.more ?_ ?_⟩
  · rw [← hu₀]; exact hH.point 0
  · filter_upwards [hh,ho] with p hp h' using (hp 0).2.2.trans h'.1
  · rw [← hu₁]; exact hH.point 1
  filter_upwards [hh,ho] with p hp h' using (hp 1).2.2.trans h'.2.1


theorem PassageCharts.link (h : PassageCharts F D Y U L A₀)
    (hd : LinkData F D G E b W q σ) (hv : v ∈ outlet L) (hu : u ∈ outlet L)
    (hx : History F D (Y v) (target (b 0)) k)
    (hy : History F D (Y u) (target (b 0)) l) :
    ∃ n : ℕ, ∃ f H, LinkMotion F D G E W Y L (v-n) (u-n) (k+n) (l+n) f H := by
  have hc : Convex ℝ (outlet L) := convex_halfSpace_lt Complex.reLm.isLinear _
  obtain ⟨p,hp⟩ := (hc.isPathConnected ⟨_,hv⟩).joinedIn _ hv _ hu
  obtain ⟨n,hn⟩ := (h.clear hd.arc (isCompact_range p.continuous) (range_subset_iff.mpr hp)).exists
  let f : J → ℂ := fun t => p t - ((n+1:ℕ):ℂ)
  have he (t : J) : f t ∈ outlet L := outlet_sub (hp t) _
  have hx' : History F D (Y (f 0)) (target (b 0)) (k+(n+1)) := by
    simpa only [f,p.source] using h.earlier hv hx (n+1)
  have hy' : History F D (Y (f 1)) (target (b 0)) (l+(n+1)) := by
    simpa only [f,p.target] using h.earlier hu hy (n+1)
  obtain ⟨m,a,H,hH⟩ := (h.move_bridge hd (p.continuous.sub continuous_const)
    he (fun t => hn _ (mem_range_self t)) hx' hy').exists
  refine ⟨n+1+m,a,H,?_⟩
  simpa only [Pi.sub_apply,p.source,p.target,sub_sub,Nat.cast_add,add_assoc] using hH

end LeanLibrary.EscapePaths
