import Mathlib

/-!
# Two conjugates in the identity component of the compactly supported diffeomorphism group

Source: https://mathoverflow.net/questions/275198
Question: Jarek Kędra. Formalization: ANaka.

Diffeomorphisms are smooth, and a compactly supported isotopy is the identity
outside one compact set throughout its parameter interval. The source's
comments explicitly discuss this support convention. We use the standard
smooth (C-infinity) convention. The opening fixed n >= 1
is read as an arbitrary positive dimension. The inverse isotopy is jointly
smooth too, as follows for a smooth family of diffeomorphisms from the
parameter-dependent inverse function theorem. Smoothness is required only
on the closed parameter strip; no behavior outside that interval is imposed.
-/

open scoped ContDiff

namespace OMA.S_mo_275198

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Membership in the smooth compactly supported identity component. -/
def InGroup {n : ℕ} (h : E n ≃ₜ E n) : Prop :=
  ∃ (H : ℝ → E n ≃ₜ E n) (K : Set (E n)),
    IsCompact K ∧ H 0 = Homeomorph.refl (E n) ∧ H 1 = h ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × E n => H p.1 p.2)
      (Set.Icc 0 1 ×ˢ Set.univ) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × E n => (H p.1).symm p.2)
      (Set.Icc 0 1 ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, x ∉ K → H t x = x

/-- A conjugate of g or its inverse, with conjugator inside the same group.
`a.symm.trans (g.trans a)` acts as x ↦ a (g (a⁻¹ x)). -/
def SignedConjugate {n : ℕ} (g u : E n ≃ₜ E n) : Prop :=
  ∃ a : E n ≃ₜ E n, InGroup a ∧
    (u = a.symm.trans (g.trans a) ∨ u = a.symm.trans (g.symm.trans a))

/-- The empty product, one factor, or two factors, with independent signs. -/
def ProductOfAtMostTwo {n : ℕ} (g f : E n ≃ₜ E n) : Prop :=
  f = Homeomorph.refl (E n) ∨ SignedConjugate g f ∨
    ∃ u v : E n ≃ₜ E n,
      SignedConjugate g u ∧ SignedConjugate g v ∧ f = u.trans v

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ f g : E n ≃ₜ E n,
      InGroup f ∧ InGroup g ∧
      f ≠ Homeomorph.refl (E n) ∧ g ≠ Homeomorph.refl (E n) ∧
      ¬ ProductOfAtMostTwo g f := by
  sorry

end OMA.S_mo_275198
