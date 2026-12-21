module

public import LeanLibrary.ComplexDynamics.Tuning.AccessTree

/-! Orientation of an embedding in disk coordinates via a logarithm on ordered pairs. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology
open LeanLibrary.DiskRadical LeanLibrary.HybridRigidity LeanLibrary.DirectMotion
open LeanLibrary.RayReciprocity LeanLibrary.KernelEdges LeanLibrary.ClosedRay
open LeanLibrary.PositiveOrientation LeanLibrary.RayOrder LeanLibrary.DynamicalRays
open LeanLibrary.ExternalUniformization LeanLibrary.ExternalSeries LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalInfinity LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.ExternalEscape LeanLibrary.CanonicalRays LeanLibrary.Surgery Bornology
variable {E : ℂ → ℂ} {L : ℂ × ℂ → ℂ}
variable {H : ℂ ≃ₜ ℂ} {U D V J K : Set ℂ}
variable {c d w x y u v z : ℂ} {g : ℂ → ℂ} {f : ℝ → ℂ} {m n i j k N : ℕ} {α β : ℝ}

structure DirectDisk (E : ℂ → ℂ) : Prop where
  center : E 0 = 0
  maps : MapsTo E unitBall unitBall
  cont : ContinuousOn E unitBall
  inj : InjOn E unitBall
  ratio : ∃ B, ContinuousOn B puncturedBall ∧
    ∀ z ∈ puncturedBall, Complex.exp (B z) = E z / z

def diskPairs : Set (ℂ × ℂ) :=
  {p | p.1 ∈ unitBall ∧ p.2 ∈ unitBall ∧ p.1 ≠ p.2}

def chordRatio (E : ℂ → ℂ) (p : ℂ × ℂ) := (E p.1 - E p.2) / (p.1 - p.2)

structure ChordLog (E : ℂ → ℂ) (L : ℂ × ℂ → ℂ) : Prop where
  cont : ContinuousOn L diskPairs
  identity : ∀ p ∈ diskPairs, Complex.exp (L p) = chordRatio E p

theorem lift_ratio {X : Type} [TopologicalSpace X] {q : unitInterval × X → ℂ} {B : X → ℂ}
    (hc : Continuous q) (hn : ∀ p, q p ≠ 0) (hb : Continuous B)
    (he : ∀ x, Complex.exp (B x) = q (0,x)) :
    ∃ l : X → ℂ, Continuous l ∧ ∀ x, Complex.exp (l x) = q (1,x) := by
  let e : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨Complex.exp z,Complex.exp_ne_zero z⟩
  let Q : C(unitInterval × X, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨q p,hn p⟩,hc.subtype_mk hn⟩
  let b : C(X, ℂ) := ⟨B,hb⟩
  have hh (x : X) : Q (0,x) = e (b x) := Subtype.ext (he x).symm
  have hh' : IsCoveringMap e := Complex.isCoveringMap_exp
  let l := hh'.liftHomotopy Q b hh
  exact ⟨fun x => l (1,x), l.continuous.comp (continuous_const.prodMk continuous_id),
    fun x => congrArg Subtype.val (congrFun (hh'.liftHomotopy_lifts Q b hh) (1,x))⟩

def chordBase (p : diskPairs) := (p.val.1-p.val.2)/2

def chordPath (t : unitInterval) (p : diskPairs) : ℂ × ℂ :=
  ((1-(t:ℝ)) • chordBase p + (t:ℝ) • p.val.1, (t:ℝ) • p.val.2)

theorem chord_base_mem (p : diskPairs) : chordBase p ∈ puncturedBall := by
  obtain ⟨ha,hb,hne⟩ := p.property
  refine ⟨mem_ball_zero_iff.mpr ?_,div_ne_zero (sub_ne_zero.mpr hne) (by norm_num)⟩
  rw [chordBase,norm_div,Complex.norm_ofNat]
  linarith [norm_sub_le p.val.1 p.val.2,mem_ball_zero_iff.mp ha,mem_ball_zero_iff.mp hb]

theorem chord_path_mem (t : unitInterval) (p : diskPairs) : chordPath t p ∈ diskPairs := by
  obtain ⟨ha,hb,hne⟩ := p.property
  have ht := sub_nonneg.mpr t.property.2
  have he := sub_add_cancel (1:ℝ) (t:ℝ)
  refine ⟨convex_ball (0:ℂ) 1 (chord_base_mem p).1 ha ht t.property.1 he,?_,?_⟩
  · simpa only [unitBall,chordPath,smul_zero,zero_add] using
      convex_ball (0:ℂ) 1 (mem_ball_self one_pos) hb ht t.property.1 he
  · intro h
    have hh : (1+(t:ℝ) : ℂ)*(p.val.1-p.val.2) = 0 := by
      simp only [chordPath,chordBase,real_smul,ofReal_sub,ofReal_one] at h
      linear_combination 2*h
    exact mul_ne_zero (show (1+(t:ℝ) : ℂ) ≠ 0 by exact_mod_cast
      (show (1:ℝ) + (t:ℝ) ≠ 0 from (by linarith [t.property.1] : (0:ℝ) < 1+(t:ℝ)).ne'))
      (sub_ne_zero.mpr hne) hh

theorem DirectDisk.chord_log (h : DirectDisk E) : ∃ L, ChordLog E L := by
  obtain ⟨B,hB,hB'⟩ := h.ratio
  have hc : ContinuousOn (chordRatio E) diskPairs := by
    exact ((h.cont.comp continuousOn_fst (show MapsTo Prod.fst diskPairs unitBall from fun _ hp => hp.1)).sub
      (h.cont.comp continuousOn_snd (show MapsTo Prod.snd diskPairs unitBall from fun _ hp => hp.2.1))).div
      (continuousOn_fst.sub continuousOn_snd) (fun _ hp => sub_ne_zero.mpr hp.2.2)
  have hn (p : ℂ × ℂ) (hp : p ∈ diskPairs) : chordRatio E p ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr ((h.inj.ne hp.1 hp.2.1) hp.2.2)) (sub_ne_zero.mpr hp.2.2)
  let q := fun p : unitInterval × diskPairs => chordRatio E (chordPath p.1 p.2)
  have hc' : Continuous q := hc.comp_continuous
    (by unfold chordPath chordBase; fun_prop) (fun p => chord_path_mem p.1 p.2)
  have hb : Continuous (B ∘ chordBase) :=
    hB.comp_continuous (by unfold chordBase; fun_prop) chord_base_mem
  have he (p : diskPairs) : Complex.exp ((B ∘ chordBase) p) = q (0,p) := by
    rw [comp_apply,hB' _ (chord_base_mem p)]
    simp [q,chordPath,chordRatio,h.center]
  obtain ⟨l,hl,hl'⟩ := lift_ratio hc' (fun p => hn _ (chord_path_mem p.1 p.2)) hb he
  classical
  let L : ℂ × ℂ → ℂ := fun p => if hp : p ∈ diskPairs then l ⟨p,hp⟩ else 0
  refine ⟨L,continuousOn_iff_continuous_domRestrict.mpr ?_,fun p hp => ?_⟩
  · have heq : diskPairs.domRestrict L = l := by
      funext p
      simp [Set.domRestrict,L,p.property]
    rwa [heq]
  · simpa [L,hp,q,chordPath] using hl' ⟨p,hp⟩

end LeanLibrary.Tuning
