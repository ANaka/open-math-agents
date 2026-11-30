import Mathlib

/-!
# Uniqueness of the Lipschitz structure on the 4-sphere

Source: https://mathoverflow.net/questions/451421
Question: Piotr Hajlasz. Formalization: ANaka (agent codex, model gpt-6-astra).

A Lipschitz structure is represented by a covering atlas whose changes of
coordinates are locally bi-Lipschitz. The atlas need not be maximal: passing
to its maximal compatible atlas gives the same structure. This convention
is the definition in J. Rosenberg, Applications of analysis on Lipschitz
manifolds, Section 1, pp. 270-271, https://www.math.umd.edu/~jmr/Lip.pdf .

Uniqueness means equivalence by a homeomorphism that is locally bi-Lipschitz
in these coordinates. The homeomorphism need not be the identity; literal
equality of atlases is not the question. Both atlases live on the standard
topological sphere, so all Lipschitz structures on that topological manifold
are quantified over. No smoothability assumption is made.
-/

namespace OMA.S_mo_451421

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev Sphere4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

/-- Local Lipschitz control of a coordinate map and its inverse. -/
def IsLocallyBiLipschitz (e : OpenPartialHomeomorph E4 E4) : Prop :=
  LocallyLipschitzOn e.source e ∧ LocallyLipschitzOn e.target e.symm

/-- `ChartedSpace` supplies open charts covering the whole topological sphere. -/
def IsLipschitzAtlas (A : ChartedSpace E4 Sphere4) : Prop :=
  ∀ e ∈ A.atlas, ∀ f ∈ A.atlas,
    IsLocallyBiLipschitz (e.symm.trans f)

/-- A Lipschitz equivalence between the structures represented by two atlases.
The source of this partial map is exactly the overlap where all three maps
are defined. Its inverse represents the inverse homeomorphism in reverse
coordinates, so both directions are required. -/
def EquivalentAtlases (A B : ChartedSpace E4 Sphere4) : Prop :=
  ∃ h : Sphere4 ≃ₜ Sphere4, ∀ e ∈ A.atlas, ∀ f ∈ B.atlas,
    IsLocallyBiLipschitz ((e.symm.trans h.toOpenPartialHomeomorph).trans f)

/-- Does the topological 4-sphere have only one Lipschitz structure up to
Lipschitz equivalence? -/
theorem main : ∀ A B : ChartedSpace E4 Sphere4,
    IsLipschitzAtlas A → IsLipschitzAtlas B → EquivalentAtlases A B := by
  sorry

end OMA.S_mo_451421
