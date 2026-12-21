module

public import LeanLibrary.ComplexDynamics.EscapePaths.FixedHeightPaths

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

variable {B₃ : ℕ → ℂ → ℂ}


theorem Crossing.unmirror (h : Crossing (F ∘ angleMirror) R) : Crossing F R := by
  obtain ⟨S,u,v,hb,hu,hv,hr,hn,hp⟩ := h
  have he (z : ℂ) : (angleMirror z).im = z.im := by simp [angleMirror]
  have hx (z : ℂ) : (angleMirror z).re = -z.re := by simp [angleMirror]
  refine ⟨angleMirror '' S,angleMirror v,angleMirror u,
    ⟨hb.compact.image angle_cont,hb.connected.image _ angle_cont.continuousOn,
      mem_image_of_mem _ hb.right,mem_image_of_mem _ hb.left,
      by rw [he,hb.right_im],by rw [he,hb.left_im],by rw [hx,zero_re];linarith,
      by rw [hx,zero_re];linarith,?_,?_⟩,by rw [hx];linarith,by rw [hx];linarith,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [he];exact hb.below _ hz
  · rintro ⟨z,hz,h₀⟩
    have hh : z = 0 := by simpa [angleMirror] using h₀
    exact hb.avoids (hh ▸ hz)
  · rintro _ ⟨z,hz,rfl⟩ h₀
    rw [he] at h₀
    rw [hx,abs_neg]
    exact hr z hz h₀
  · rintro _ ⟨z,hz,rfl⟩
    simpa [angleMirror] using hn z hz
  rintro _ ⟨z,hz,rfl⟩ h₀
  rw [he] at h₀
  exact hp _ hz h₀

theorem Physical.reflected (h : Physical E Pₙ) :
    Physical (reverseSet E) (fun n => Pₙ n ∘ angleMirror) := by
  intro r
  filter_upwards [h r] with n hn z hz hr
  have hv : angleMirror z ∈ escaping E n := by
    change conj (turn z) ∈ E n (angleMirror z) at hz
    rwa [mirror_rotation] at hz
  have hu := hn _ hv (by simpa [angleMirror] using hr)
  exact ⟨by simpa [angleMirror] using hu.1,hu.2⟩

theorem FullRead.reflected (h : FullRead D G E) :
    FullRead (flip D) (reverseFamily G) (reverseSet E) := by
  intro a z hz
  filter_upwards [(pair_tend a z).eventually (h _ _ hz)] with p hp hn hm
  have h₀ : conj p.2.2 ≠ 0 := by simpa using hn
  have h₁ : G p.1 (angleMirror p.2.1,conj p.2.2) ≠ 0 := by simpa [reverseFamily] using hm
  simpa only [reflectPair,reverseSet,mem_preimage,flip,reverseFamily,
    starRingEnd_self_apply] using hp h₀ h₁

theorem InvariantArc.reflected (h : InvariantArc F D q σ) :
    InvariantArc (mirror F) (flip D) (conj ∘ q) σ :=
  ⟨continuous_conj.comp h.cont,by simp [h.start],by simp [h.stop],
    fun t ht => by simpa using h.nonzero t ht,fun t => by simpa [flip] using h.inside t,
    h.motion,fun t => by simp [mirror,h.step],h.order⟩

end LeanLibrary.EscapePaths
