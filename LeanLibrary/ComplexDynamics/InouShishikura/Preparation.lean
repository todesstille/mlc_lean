module

public import LeanLibrary.ComplexDynamics.InouShishikura.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe

public section

namespace LeanLibrary.InouShishikura

/-- Parametrization used to transfer a univalent normalization to the unit disk. -/
@[expose] noncomputable def diskParam (z : ℂ) : ℂ := -2 * z / (1 + z / 2) ^ 2

end LeanLibrary.InouShishikura
