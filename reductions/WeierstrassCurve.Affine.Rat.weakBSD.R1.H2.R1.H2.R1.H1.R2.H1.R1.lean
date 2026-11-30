import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2

/-!
# Reduction of finiteness of `Ш(E)[p]` for arbitrary prime `p`

Reduces `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2.H1`
(`∀ E [E.IsElliptic] p, p.Prime → Finite {x : E.tateShafarevich // p • x = 0}`)
to two pure, self-contained elliptic-curve statements (with zero cohomology, zero Selmer
groups, and zero custom definitions):
1. `H1`: Multiplication-by-`p` on `E(ℚ̄)` is surjective and `E[p](ℚ̄)` is finite.
2. `H2`: Good-reduction local unramifiedness of `p`-division points at primes `v ∤ p Δ`.

The `main` theorem proves the entire prime-`p` Kummer descent, Selmer-group finiteness
`F(S, p)` over `F = K(E[p], ζ_p)`, common splitting field, and continuous-cohomology
comparison bridge (generically over any number field `K`, specialised to `ℚ` at the end).

Provenance of reused general-`n` blocks (from merged `weakBSD.R1.H2.R1.H1` by @carterleffen):
- `EllipticCurves` (`Basic`, `FractionalIdeal`, `SIntegers`, `SelmerGroup`) by Michael Stoll
  and contributors (Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0).
- `statements`, `ShaTorsion`, `ShaDescent`, `ShaKummer`, `LocalKummerRestriction`,
  `UnramifiedKummer`, `Dedekind`, `Local`, `DegreeOne`, `ShaBridge` by @carterleffen.
-/

/- ===== begin EllipticCurves/Mathlib/Basic.lean (EllipticCurves @ c4c72f486112) ===== -/
section

/-
# Material for Mathlib

This file collects the general-purpose results developed for `EllipticCurves.WeakMordellWeil`
that have nothing to do with elliptic curves and look like candidates for Mathlib.

* `MonoidHom.ofMapMulMulEqOne`: build a `MonoidHom` from `f 1 = 1` and
  `a * b * c = 1 → f a * f b * f c = 1`.
* `Valuation.map_eval_eq_of_one_lt` and `Valuation.le_one_of_root_monic`: dominance of the
  leading term of a monic polynomial with integral coefficients, and integrality of its roots.
  `Valuation.eq_one_of_mul_eq_one`: a factor of a unit is a unit, provided both factors are
  integral.
* `IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one`,
  `.below` (the prime lying below a prime of an integral extension), `.primesAbove` and its
  finiteness `.primesAbove_finite`,
  `IsDedekindDomain.selmerGroupAbove`, `.valuationOfNeZero_eq_iff`,
  `.dvd_toAdd_valuationOfNeZero`, `.valuationOfNeZeroMod_mk` and
  `.valuationOfNeZeroMod_mk_eq_one_iff`, which turns the Selmer condition into a
  divisibility of valuations; `Set.integer_mono` and `Set.unit_mono`, monotonicity of the
  `S`-integers and `S`-units in `S`. (`Mathlib.RingTheory.DedekindDomain.SelmerGroup` has a
  `TODO` about the `Multiplicative`/`Additive` defeq abuse in `valuationOfNeZeroMod`
  and provides no API for it.)
* `Units.modPow`, the group of `n`-th power classes of units, which
  `Mathlib.RingTheory.DedekindDomain.SelmerGroup` has only as a local notation, together
  with `map`, `congr` and `piEquiv`.
* Division with remainder by a monic polynomial: `Polynomial.Monic.divByMonic_mul_add`,
  `.modByMonic_mul_add`, `modByMonic_mem_degreeLT`, `divByMonic_mem_degreeLT`.
* `isIntegralClosure_int_integralClosure`, `NumberField.finite_classGroup_integralClosure` and
  `NumberField.fg_units_integralClosure`: the class number theorem and the finite generation of
  the unit group for the integral closure of `𝓞 K` in a finite extension of a number field `K`;
  `NumberField.subsingleton_classGroup_integralClosure` and
  `NumberField.finrank_additive_units_integralClosure` transport triviality of the class
  group and the unit rank from `𝓞 L`.
* `AdjoinRoot.discr_powerBasis_eq_discr`, `NumberField.exists_eq_discr_mul_sq`,
  `RingOfIntegers.isPrincipalIdealRing_of_finrank_eq_three_of_abs_discr_le` and
  `RingOfIntegers.finrank_additive_units_of_discr_neg`/`_pos`: the discriminant of the power
  basis of `K[X]/(f)` is `f.discr`; the field discriminant is any integral power-basis
  discriminant divided by a square; a cubic field with `|discr| ≤ 49` has trivial class group
  (Minkowski bound), and the sign of its discriminant determines the unit rank (Dirichlet).
* `AdjoinRoot.norm_mk_eq_resultant`: for monic `g`, the norm of `AdjoinRoot.mk g p` is the
  resultant of `g` and `p`. This links `Polynomial.resultant` to `Algebra.norm`.
* `AdjoinRoot.equivPiFactors`: for nonzero squarefree `f`, `K[X]/(f)` is the product of the
  fields `K[X]/(p)` over the monic irreducible factors `p` of `f`, and the induced
  `AdjoinRoot.modPowEquivPiFactors` on `n`-th power classes of units.
* `Polynomial.discr_X_sub_C_mul`: splitting off a linear factor multiplies the discriminant
  by the square of the evaluation, `((X - C x) * g).discr = g.discr * g.eval x ^ 2`.
* `Matrix.det_blockDiagonal'`, `LinearMap.det_pi'`, `Algebra.norm_prod`, `Algebra.norm_pi`:
  determinants and norms on (dependent) products decompose as products; together with
  `AdjoinRoot.norm_eq_prod_norm_projFactor`, the norm on `K[X]/(f)` as the product of the
  norms on the field factors.
* General helpers extracted from the rank example: `Squarefree.map` (transport along a
  `MulEquiv`), `Polynomial.Monic.irreducible_map_fraction_map_of_irreducible_map`
  (irreducibility over the fraction field via reduction modulo a prime),
  `Polynomial.Factors.coe_eq`, `AdjoinRoot.isIntegralElem_root_of_map`,
  `AdjoinRoot.finrank_eq_natDegree`, and the `IsPrincipalIdealRing (𝓞 ℚ)` instance.
-/

section modPow

/-- The group of `n`-th power classes of units of `α`. This is the group underlying the
Selmer groups of `Mathlib.RingTheory.DedekindDomain.SelmerGroup`, where it only exists
as a local notation. -/
private abbrev Units.modPow (α : Type*) [CommMonoid α] (n : ℕ) : Type _ :=
  αˣ ⧸ (powMonoidHom n : αˣ →* αˣ).range

end modPow

section DedekindDomain

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A nonzero element of the fraction field of a Dedekind domain has trivial valuation at all
but finitely many primes. -/
lemma IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact h
  · exact .inl h

lemma Set.unit_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) : S.unit K ≤ T.unit K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)

/-- Ideal-level divisibility characterization of `Associates.count`: the multiplicity of `v` in
`J` is at least `k` iff `v ^ k` divides `J`. -/
lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff_le {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {J : Ideal A} (hJ : J ≠ ⊥) (k : ℕ) :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors ↔ J ≤ v.asIdeal ^ k := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]

/-- Divisibility characterization of `Associates.count` for a height one prime: the `v`-adic
valuation of `x` is at least `k` iff `x ∈ v ^ k`. -/
lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {x : A} (hx : x ≠ 0) (k : ℕ) :
    k ≤ Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {x})).factors ↔
      x ∈ v.asIdeal ^ k := by
  rw [v.le_count_iff_le (fun h ↦ hx (Ideal.span_singleton_eq_bot.mp h)) k,
    Ideal.span_singleton_le_iff_mem]

/-- The `Multiplicative ℤ`-valued valuation of a unit is determined by the `ℤᵐ⁰`-valued one. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff (v : HeightOneSpectrum R)
    (u : Kˣ) (m : Multiplicative ℤ) :
    v.valuationOfNeZero u = m ↔ v.valuation K (u : K) = (m : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]

/-- The image of the class of a unit `u` under the `v`-adic valuation mod `n` is the class in
`ZMod n` of the `v`-adic order of `u`. This is the computation rule that
`Mathlib.RingTheory.DedekindDomain.SelmerGroup` lacks; it holds by definition, but the
`Multiplicative`/`Additive` defeq abuse in `valuationOfNeZeroMod` blocks unfolding it by hand. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk (v : HeightOneSpectrum R)
    (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod n) :=
  rfl

/-- The class of a unit `u` in `Units.modPow K n` has trivial image under the `v`-adic valuation
mod `n` exactly when the `v`-adic valuation of `u` is divisible by `n`. -/
lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
    (v : HeightOneSpectrum R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  rw [valuationOfNeZeroMod_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

end DedekindDomain

end
/- ===== end EllipticCurves/Mathlib/Basic.lean ===== -/

/- ===== begin EllipticCurves/Mathlib/FractionalIdeal.lean (EllipticCurves @ c4c72f486112) ===== -/
section

/-
# The group of fractional ideals is free abelian on the primes

Let `R` be a Dedekind domain with fraction field `K`. The nonzero fractional ideals of `R` form a
group `(FractionalIdeal R⁰ K)ˣ` (every nonzero fractional ideal is invertible), and unique
factorization says this group is free abelian on the height one primes. Mathlib has all the
valuation bookkeeping (`IsDedekindDomain.HeightOneSpectrum.count` and the factorization lemmas in
`Mathlib.RingTheory.DedekindDomain.Factorization`) but does not package the isomorphism itself;
this file does.

## Main definitions and results

* `FractionalIdeal.factorization`: the isomorphism
  `(FractionalIdeal R⁰ K)ˣ ≃* Multiplicative (HeightOneSpectrum R →₀ ℤ)`, sending a fractional
  ideal to its tuple of valuations.
* `FractionalIdeal.exists_pow_eq`: **`n`-th roots** — a fractional ideal all of whose valuations
  are divisible by `n` is an `n`-th power. This is the key input to the fundamental exact sequence
  of the Selmer group.
* `FractionalIdeal.prod_count`, `count_injective`: a nonzero fractional ideal is the product of
  `v ^ (count v)` over the primes, and is determined by its valuations.

This is general material, candidate for upstreaming to Mathlib.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors Classical

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace FractionalIdeal

/-
### The kernel of the principal-ideal map

The principal fractional ideal `(x)` is trivial exactly when `x` comes from a unit of `R`. This
identifies `ker toPrincipalIdeal` with the units of `R`, the left end of the ideal class exact
sequence. This part needs `R` to be a domain only.
-/

section PrincipalIdeal

variable [IsDomain R]

lemma spanSingleton_eq_one_iff {x : K} (hx : x ≠ 0) :
    spanSingleton R⁰ x = 1 ↔ ∃ a : Rˣ, algebraMap R K a = x := by
  constructor
  · intro h
    have hinv : spanSingleton R⁰ x⁻¹ = 1 := by rw [← spanSingleton_inv, h, inv_one]
    obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp (h ▸ mem_spanSingleton_self R⁰ x)
    obtain ⟨b, hb⟩ := (mem_one_iff R⁰).mp (hinv ▸ mem_spanSingleton_self R⁰ x⁻¹)
    have hab : a * b = 1 := IsFractionRing.injective R K (by
      rw [map_mul, ha, hb, mul_inv_cancel₀ hx, map_one])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr a.isUnit, coeIdeal_top]

/-- `toPrincipalIdeal x = 1` exactly when `x` is a unit of `R`: the kernel of the principal-ideal
map is the image of `Rˣ`. -/
lemma toPrincipalIdeal_eq_one_iff (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, spanSingleton_eq_one_iff u.ne_zero]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩

/-- `ClassGroup.mk I = 1` exactly when the unit fractional ideal `I` is principal, with the
generator provided as a unit of `K`. Variant of `ClassGroup.mk_eq_one_iff` avoiding
`Submodule.IsPrincipal`. -/
lemma _root_.ClassGroup.mk_eq_one_iff_exists {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff]
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := hI.principal
    have hx' : (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ x := by
      apply Subtype.coe_injective
      simp only [val_eq_coe, hx, coe_spanSingleton]
    have hx0 : x ≠ 0 := fun h ↦ Units.ne_zero I (by rw [hx', h, spanSingleton_zero])
    exact ⟨Units.mk0 x hx0, by rw [← Units.val_inj, coe_toPrincipalIdeal, hx']; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩

end PrincipalIdeal

variable [IsDedekindDomain R]

/-- A nonzero fractional ideal is the product `∏ v ^ (count v)` over the height one primes. -/
theorem prod_count {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ count K v I = I := by
  obtain ⟨a, J, ha, haJ⟩ := exists_eq_spanSingleton_mul I
  simp_rw [fun v ↦ count_well_defined K v hI haJ]
  exact finprod_heightOneSpectrum_factorization hI haJ

/-- The prime `v` as a unit of the group of fractional ideals. -/
private noncomputable def unitOfPrime (v : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)

@[simp] lemma coe_unitOfPrime (v : HeightOneSpectrum R) :
    ((unitOfPrime v : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = v.asIdeal := rfl

/-- The finitely-supported tuple of valuations of a unit fractional ideal. -/
private noncomputable def toFinsupp (I : (FractionalIdeal R⁰ K)ˣ) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v ↦ count K v (I : FractionalIdeal R⁰ K)) (by
    have := finite_factors (I : FractionalIdeal R⁰ K)
    simpa [Function.support, Filter.eventually_cofinite] using this)

@[simp] lemma toFinsupp_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    toFinsupp I v = count K v (I : FractionalIdeal R⁰ K) := rfl

/-- The unit fractional ideal `∏ v ^ (g v)`. -/
private noncomputable def ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) : (FractionalIdeal R⁰ K)ˣ :=
  g.prod (fun v e ↦ unitOfPrime v ^ e)

lemma coe_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) :
    ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
      = g.prod (fun v e ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ e) := by
  rw [ofFinsupp, ← Units.coeHom_apply, map_finsuppProd]
  simp [Units.coeHom]

lemma count_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) (v : HeightOneSpectrum R) :
    count K v ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = g v := by
  rw [coe_ofFinsupp, count_finsuppProd]

/-- A unit fractional ideal is determined by its valuations. -/
lemma count_injective {I J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, count K v (I : FractionalIdeal R⁰ K) = count K v (J : FractionalIdeal R⁰ K)) :
    I = J := by
  apply Units.ext
  rw [← prod_count (Units.ne_zero I), ← prod_count (Units.ne_zero J)]
  exact finprod_congr fun v ↦ by rw [h v]

/-- The `v`-adic valuation of `x : K` is `exp (- count v (x))`: the `count` of the principal
fractional ideal generated by `x` recovers the adic valuation. -/
theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (- count K v (spanSingleton R⁰ x)) := by
  have key (r : R) (hr : r ≠ 0) : v.valuation K (algebraMap R K r) =
      WithZero.exp (- count K v (spanSingleton R⁰ (algebraMap R K r))) := by
    rw [valuation_of_algebraMap, intValuation_apply, v.intValuationDef_if_neg hr,
      ← coeIdeal_span_singleton, count_coe K v (by simpa using hr)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hsa : spanSingleton R⁰ (algebraMap R K a) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hsb : spanSingleton R⁰ (algebraMap R K (b:R)) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hcount : count K v (spanSingleton R⁰ (algebraMap R K a / algebraMap R K (b:R))) =
      count K v (spanSingleton R⁰ (algebraMap R K a)) -
        count K v (spanSingleton R⁰ (algebraMap R K (b:R))) := by
    rw [← spanSingleton_div_spanSingleton, div_eq_mul_inv, count_mul K v hsa (inv_ne_zero hsb),
      count_inv, sub_eq_add_neg]
  rw [map_div₀, key a ha0, key (b:R) hb0, hcount, div_eq_mul_inv, ← WithZero.exp_neg,
    ← WithZero.exp_add]
  congr 1
  ring

/-- The `v`-adic order of a unit `x : Kˣ` is `- count v (x)`: the additive form of
`valuation_eq_exp_neg_count`. -/
theorem toAdd_valuationOfNeZero (v : HeightOneSpectrum R) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      - count K v (spanSingleton R⁰ (x : K)) := by
  have h : (v.valuationOfNeZero x : WithZero (Multiplicative ℤ)) =
      WithZero.exp (- count K v (spanSingleton R⁰ (x : K))) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, valuation_eq_exp_neg_count v x.ne_zero]
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj] at h
  rw [h, toAdd_ofAdd]

/-
### The `n`-th root as a homomorphism

On the subgroup of fractional ideals all of whose valuations are divisible by `n`, the `n`-th
root is a genuine group homomorphism (not merely an existence statement): dividing every
valuation by `n` is additive there.
-/

section NthRoot

variable (R K)

/-- The subgroup of fractional ideals whose valuations are all divisible by `n`. -/
private def nDivisible (n : ℕ) : Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {I | ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K)}
  one_mem' v := by rw [Units.val_one, count_one]; exact dvd_zero _
  mul_mem' {I J} hI hJ v := by
    rw [Units.val_mul, count_mul K v (Units.ne_zero I) (Units.ne_zero J)]
    exact dvd_add (hI v) (hJ v)
  inv_mem' {I} hI v := by
    rw [Units.val_inv_eq_inv_val, count_inv]; exact (hI v).neg_right

/-- The `n`-th root ideal of `I`: its valuations divided by `n`. -/
private noncomputable def nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) : (FractionalIdeal R⁰ K)ˣ :=
  ofFinsupp (Finsupp.mapRange (· / (n:ℤ)) (by simp) (toFinsupp I))

lemma count_nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    count K v (nthRootFun R K n I : FractionalIdeal R⁰ K) =
      count K v (I : FractionalIdeal R⁰ K) / n := by
  rw [nthRootFun, count_ofFinsupp, Finsupp.mapRange_apply, toFinsupp_apply]

/-- The `n`-th root as a group homomorphism on the `n`-divisible subgroup. -/
private noncomputable def nthRootHom (n : ℕ) : nDivisible R K n →* (FractionalIdeal R⁰ K)ˣ where
  toFun I := nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ)
  map_one' := count_injective fun v ↦ by
    simp only [count_nthRootFun, Subgroup.coe_one, Units.val_one, count_one, Int.zero_ediv]
  map_mul' I J := count_injective fun v ↦ by
    rw [count_nthRootFun, Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _),
      count_nthRootFun, count_nthRootFun, Subgroup.coe_mul, Units.val_mul,
      count_mul K v (Units.ne_zero _) (Units.ne_zero _), Int.add_ediv_of_dvd_left (I.2 v)]

variable {R K} in
@[simp] lemma nthRootHom_apply (n : ℕ) (I : nDivisible R K n) :
    nthRootHom R K n I = nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ) := rfl

/-- The `n`-th root homomorphism is a genuine `n`-th root. -/
lemma nthRootHom_pow (n : ℕ) (I : nDivisible R K n) :
    (nthRootHom R K n I) ^ n = (I : (FractionalIdeal R⁰ K)ˣ) := by
  apply count_injective
  intro v
  rw [Units.val_pow_eq_pow_val, count_pow, nthRootHom_apply,
    count_nthRootFun, Int.mul_ediv_cancel' (I.2 v)]

end NthRoot

/-
### The `n`-th-root class map and its kernel

For a unit `u : Kˣ` whose principal ideal has all valuations divisible by `n`, the `n`-th root
`𝔞` of `(u)` has a well-defined class in `ClassGroup R`. The class vanishes exactly when `u` is
a unit of `R` times an `n`-th power in `Kˣ` — the exactness of the fundamental sequence
`1 → Rˣ/(Rˣ)ⁿ → K(∅,n) → Cl(R)[n]` at the middle spot, stated here before any quotients are
taken.
-/

section NthRootClass

variable (R K)

/-- The units of `K` whose principal fractional ideal has all valuations divisible by `n`. -/
private def unitsNDivisible (n : ℕ) : Subgroup Kˣ :=
  Subgroup.comap (toPrincipalIdeal R K) (nDivisible R K n)

/-- The restriction of `toPrincipalIdeal` to `unitsNDivisible`, into the `n`-divisible
subgroup. -/
private noncomputable def unitsNDivisibleToNDivisible (n : ℕ) :
    unitsNDivisible R K n →* nDivisible R K n :=
  ((toPrincipalIdeal R K).comp (unitsNDivisible R K n).subtype).codRestrict _ (fun x ↦ x.2)

@[simp] lemma coe_unitsNDivisibleToNDivisible (n : ℕ) (u : unitsNDivisible R K n) :
    (unitsNDivisibleToNDivisible R K n u : (FractionalIdeal R⁰ K)ˣ) =
      toPrincipalIdeal R K (u : Kˣ) := rfl

/-- The `n`-th-root class map: the class of the `n`-th root of the principal ideal `(u)`. -/
private noncomputable def nthRootClass (n : ℕ) : unitsNDivisible R K n →* ClassGroup R :=
  (ClassGroup.mk K).comp ((nthRootHom R K n).comp (unitsNDivisibleToNDivisible R K n))

@[simp]
lemma nthRootClass_apply (n : ℕ) (u : unitsNDivisible R K n) :
    nthRootClass R K n u =
      ClassGroup.mk K (nthRootHom R K n (unitsNDivisibleToNDivisible R K n u)) :=
  rfl

/-- **Exactness of the fundamental sequence at the middle spot**: the `n`-th-root class of `u`
vanishes exactly when `u` is a unit of `R` times an `n`-th power. -/
lemma nthRootClass_eq_one_iff {n : ℕ} (hn : n ≠ 0) (u : unitsNDivisible R K n) :
    nthRootClass R K n u = 1 ↔
      ∃ (a : Rˣ) (w : Kˣ), Units.map (algebraMap R K : R →* K) a * w ^ n = (u : Kˣ) := by
  rw [nthRootClass_apply, ClassGroup.mk_eq_one_iff_exists]
  constructor
  · intro ⟨w, hw⟩
    -- the `n`-th power of the found generator `w` generates `(u)`, so `u / wⁿ` is a unit of `R`
    have hpow : toPrincipalIdeal R K (w ^ n) = toPrincipalIdeal R K (u : Kˣ) := by
      rw [map_pow, hw, nthRootHom_pow, coe_unitsNDivisibleToNDivisible]
    have h1 : toPrincipalIdeal R K ((u : Kˣ) * (w ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, hpow, mul_inv_cancel]
    obtain ⟨a, ha⟩ := (toPrincipalIdeal_eq_one_iff _).mp h1
    exact ⟨a, w, by rw [ha]; group⟩
  · intro ⟨a, w, hw⟩
    -- `w` generates the `n`-th root: its valuations are `count (u) / n`
    refine ⟨w, count_injective fun v ↦ ?_⟩
    have hcu : count K v ((toPrincipalIdeal R K (u : Kˣ) : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) = n * count K v
          ((toPrincipalIdeal R K w : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) := by
      rw [← hw, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        count_mul K v (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), count_pow,
        (toPrincipalIdeal_eq_one_iff _).mpr ⟨a, rfl⟩, Units.val_one, count_one, zero_add]
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcu,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hn)]

end NthRootClass

end FractionalIdeal

end
/- ===== end EllipticCurves/Mathlib/FractionalIdeal.lean ===== -/

/- ===== begin EllipticCurves/Mathlib/SIntegers.lean (EllipticCurves @ c4c72f486112) ===== -/
section

/-
# The ring of `S`-integers is a Dedekind domain

Let `R` be a Dedekind domain with fraction field `K` and let `S` be a set of primes of `R`.
`Mathlib.RingTheory.DedekindDomain.SInteger` defines the subalgebra `Set.integer S K` of
`S`-integers, `𝒪_S = {x : K | ∀ v ∉ S, v x ≤ 1} = ⋂_{v ∉ S} R_v`, but proves nothing about its
ring structure. This file develops it. The goal is:

* `𝒪_S` is a Dedekind domain with fraction field `K`;
* its height one primes are exactly the `v ∉ S`, via `v ↦ 𝒪_S ∩ v`;
* its class group is `Cl(R)` modulo the subgroup generated by the classes of the `v ∈ S`.

These are the facts needed in `EllipticCurves.Mathlib.SelmerGroup` to construct the right-hand
map of the fundamental exact sequence, and they reduce the whole exact sequence to the case
`S = ∅`, where the map to the class group is simply `x ↦ [𝔞]` for the ideal with `𝔞 ^ n = (x)`.
They are of independent interest, and Mathlib has none of them.

## A warning

`𝒪_S` is **not** in general a localization of `R`. Localizing at
`M = {r : R | r ≠ 0 ∧ ∀ v ∉ S, v r = 1}` gives a subring of `𝒪_S`, but it can be strictly
smaller: if `Cl(R) ≅ ℤ` is generated by the class of a single prime `v` and `S = {v}`, then
`M = Rˣ`, because no power `v ^ k` with `k ≠ 0` is principal; yet `𝒪_S ⊋ R`, since for any
integral ideal `𝔞` in the class of `v` the fractional ideal `𝔞 * v⁻¹` is principal, generated by
some `x` with `v x < 1` and `w x ≤ 1` for `w ≠ v`. So `𝒪_S` has to be handled as a general
overring of `R`, not as a ring of fractions.

The classical statement in the appropriate generality is that *every* overring of a Dedekind
domain (i.e. every ring between `R` and `K`) is a Dedekind domain. The proofs below use the
`S`-integer description directly (via the denominator-ideal argument in `map_comap_eq`), which
keeps them short; upstreaming to Mathlib might instead aim for the general overring statement.

## Implementation notes

`Set.integer S K` is a `Subalgebra R K`. Since it sits between `R` and `K`, the instance
`Localization.subalgebra.instIsFractionRingSubtypeMemSubalgebra` already makes `K` its fraction
field, so `HeightOneSpectrum`-style valuation theory applies as soon as we know it is a Dedekind
domain.

## Main statements

* `IsDedekindDomain.SInteger.isIntegrallyClosed`: `𝒪_S` is integrally closed.
* `IsDedekindDomain.SInteger.isDedekindDomain`: `𝒪_S` is a Dedekind domain.
* `IsDedekindDomain.SInteger.heightOneSpectrumEquiv`: the primes of `𝒪_S` are the `v ∉ S`, and
  `valuation_heightOneSpectrumEquiv`: the valuations restrict those of `R`.
* `IsDedekindDomain.SInteger.extendedHom_surjective` and `finite_classGroup`: extension of ideals
  `Cl(R) → Cl(𝒪_S)` is surjective, so `Cl(𝒪_S)` is finite whenever `Cl(R)` is.
* `IsDedekindDomain.SInteger.classGroupEquiv`: `Cl(𝒪_S) ≃* Cl(R) ⧸ ⟨[v] : v ∈ S⟩`.

-/

open IsDedekindDomain FractionalIdeal

open scoped nonZeroDivisors Classical

section DenomIdeal

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]

/-- The denominator ideal of `x : K`: the colon ideal `(R : x) = {r : R | r • x ∈ R}`. -/
private abbrev IsDedekindDomain.SInteger.denomIdeal (x : K) : Ideal R := (1 : Submodule R K).colon {x}

lemma IsDedekindDomain.SInteger.mem_denomIdeal_iff {x : K} {r : R} :
    r ∈ denomIdeal K x ↔ ∃ s : R, algebraMap R K r * x = algebraMap R K s := by
  rw [Submodule.mem_colon_singleton, Algebra.smul_def, Submodule.mem_one]
  exact exists_congr fun s ↦ eq_comm

end DenomIdeal

namespace IsDedekindDomain.SInteger

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

lemma toSubring_le_valuationSubring {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (S.integer K).toSubring ≤ (v.valuation K).valuationSubring.toSubring :=
  fun _ hx ↦ hx v hv

/-- The fraction field of the ring of `S`-integers is `K`. This is already an instance, as
`Set.integer S K` is a subalgebra of `K` over `R`. -/
example : IsFractionRing (S.integer K) K := inferInstance

/-- The ring of `S`-integers is integrally closed: it is an intersection of valuation subrings
of `K`, each of which is integrally closed in `K`. -/
private instance isIntegrallyClosed : IsIntegrallyClosed (S.integer K) := by
  rw [isIntegrallyClosed_iff K]
  intro x hx
  refine ⟨⟨x, fun v hv ↦ ?_⟩, rfl⟩
  -- work inside the valuation subring `V` of `v`, which contains `𝒪_S`
  set V := (v.valuation K).valuationSubring with hV
  let _ : Algebra (S.integer K) V :=
    (Subring.inclusion (toSubring_le_valuationSubring K S hv)).toAlgebra
  have _ : IsScalarTower (S.integer K) V K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance (hx.tower_top (A := V))
  rw [← hy]
  exact y.property

/-
### Primes in `S` become the unit ideal

For `v ∈ S` the inverse `v⁻¹` of `v` as a fractional ideal consists of `S`-integers, because an
element `y` with `y * v ⊆ R` can have a pole only at `v`. As `v * v⁻¹ = 1`, the extension of `v`
to `𝒪_S` is therefore the unit ideal. This is the one place where the Dedekind property of `R`
enters, and it is what makes `𝒪_S` bigger than `R`.
-/

/-- A height one prime is not contained in any other one. -/
lemma exists_mem_notMem {v w : HeightOneSpectrum R} (h : w ≠ v) :
    ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
  by_contra! hc
  exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)

/-- For `v ∈ S`, the fractional ideal `v⁻¹` consists of `S`-integers. -/
lemma mem_integer_of_mem_inv {v : HeightOneSpectrum R} (hv : v ∈ S) {y : K}
    (hy : y ∈ (v.asIdeal : FractionalIdeal R⁰ K)⁻¹) : y ∈ S.integer K := by
  intro w hw
  obtain ⟨a, ha, haw⟩ := exists_mem_notMem (show w ≠ v by rintro rfl; exact hw hv)
  have h1 : y * algebraMap R K a ∈ (1 : FractionalIdeal R⁰ K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)).mp hy _
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ ha)
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp h1
  have h2 : w.valuation K (y * algebraMap R K a) ≤ 1 := hr ▸ w.valuation_le_one r
  rwa [map_mul, w.valuation_eq_one_iff_notMem.mpr haw, mul_one] at h2

/-- For `v ∈ S`, the extension of `v` to the ring of `S`-integers is the unit ideal. -/
lemma map_asIdeal_eq_top {v : HeightOneSpectrum R} (hv : v ∈ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal = ⊤ := by
  set A := S.integer K with hA
  set M := Ideal.map (algebraMap R A) v.asIdeal with hM
  -- `1 ∈ v * v⁻¹`, as a submodule of `K`
  have h1 : (1 : K) ∈
      (v.asIdeal : FractionalIdeal R⁰ K) * (v.asIdeal : FractionalIdeal R⁰ K)⁻¹ := by
    rw [FractionalIdeal.coe_ideal_mul_inv _ v.ne_bot]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at h1
  -- every element of the product that is an `S`-integer lies in `M`
  refine Ideal.eq_top_iff_one M |>.mpr ?_
  suffices H : ∀ x ∈ (v.asIdeal : FractionalIdeal R⁰ K) * (v.asIdeal : FractionalIdeal R⁰ K)⁻¹,
      ∃ hx : x ∈ A, (⟨x, hx⟩ : A) ∈ M by
    obtain ⟨hx, hx'⟩ := H 1 (by rwa [← FractionalIdeal.coe_mul, FractionalIdeal.mem_coe] at h1)
    exact (show (⟨1, hx⟩ : A) = 1 from rfl) ▸ hx'
  intro x hx
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at hx
  refine Submodule.mul_induction_on hx (fun a ha y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · obtain ⟨a, ha', rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp
      ((FractionalIdeal.mem_coe (I := (v.asIdeal : FractionalIdeal R⁰ K))).mpr ha)
    have hyA : y ∈ A := mem_integer_of_mem_inv K S hv
      ((FractionalIdeal.mem_coe (I := (v.asIdeal : FractionalIdeal R⁰ K)⁻¹)).mpr hy)
    have haA : algebraMap R K a ∈ A := A.algebraMap_mem a
    refine ⟨mul_mem haA hyA, ?_⟩
    have he : (⟨algebraMap R K a * y, mul_mem haA hyA⟩ : A) = algebraMap R A a * ⟨y, hyA⟩ := rfl
    rw [he]
    exact Ideal.mul_mem_right _ M (Ideal.mem_map_of_mem _ ha')
  · obtain ⟨hx, hx'⟩ := hx
    obtain ⟨hy, hy'⟩ := hy
    exact ⟨add_mem hx hy, add_mem hx' hy'⟩

/-
### Ideals of `𝒪_S` are extended from `R`

Let `I` be an ideal of `𝒪_S` and `J = I ∩ R` its contraction. For `x ∈ I` the denominator ideal
`𝔡 x = {r : R | r * x ∈ R}` is divisible only by primes in `S`, because `x` is `w`-integral for
`w ∉ S`. Hence `𝔡 x * 𝒪_S = ⊤` by `map_asIdeal_eq_top`, so `1 = ∑ dᵢ cᵢ` with `dᵢ ∈ 𝔡 x` and
`cᵢ ∈ 𝒪_S`, and `x = ∑ (dᵢ * x) * cᵢ` exhibits `x` as an element of `J * 𝒪_S`, since
`dᵢ * x ∈ R ∩ I = J`.

Noetherianity is immediate from this: `J` is finitely generated as `R` is Noetherian, hence so
is its extension `I`.
-/

/-- The denominator ideal of an `S`-integer is not contained in any prime off `S`: at such a
prime `x` is integral, so it has a denominator away from the prime. -/
lemma denomIdeal_not_le {x : K} (hx : x ∈ S.integer K) {w : HeightOneSpectrum R} (hw : w ∉ S) :
    ¬ denomIdeal K x ≤ w.asIdeal := by
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x (hx w hw)
  refine fun hle ↦ d.property (hle ?_)
  rw [mem_denomIdeal_iff]
  exact ⟨n, by rw [mul_comm]; exact hnd⟩

/-- The denominator ideal of any `x : K` is nonzero: a common denominator lies in it. -/
lemma denomIdeal_ne_bot (x : K) : denomIdeal K x ≠ (⊥ : Ideal R) := by
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj R⁰ x
  refine fun h0 ↦ nonZeroDivisors.ne_zero hb ?_
  have : b ∈ denomIdeal K x := by rw [mem_denomIdeal_iff]; exact ⟨a, by rw [mul_comm]; exact hab⟩
  simpa [h0] using this

/-- The denominator ideal of an `S`-integer extends to the unit ideal of `𝒪_S`: all its prime
factors lie in `S`, and each of those extends to the unit ideal by `map_asIdeal_eq_top`. -/
lemma map_denomIdeal_eq_top {x : K} (hx : x ∈ S.integer K) :
    Ideal.map (algebraMap R (S.integer K)) (denomIdeal K x) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have h𝔭le : denomIdeal K x ≤ M.comap (algebraMap R (S.integer K)) :=
    (Ideal.le_comap_map).trans (Ideal.comap_mono hle)
  have h𝔭ne : M.comap (algebraMap R (S.integer K)) ≠ ⊥ :=
    fun h0 ↦ denomIdeal_ne_bot K x (le_bot_iff.mp (h0 ▸ h𝔭le))
  have hprime : (M.comap (algebraMap R (S.integer K))).IsPrime := hM.isPrime.comap _
  have hwS : (⟨_, hprime, h𝔭ne⟩ : HeightOneSpectrum R) ∈ S :=
    by_contra fun hwn ↦ denomIdeal_not_le K S hx hwn h𝔭le
  have htop := map_asIdeal_eq_top K S hwS
  exact hM.ne_top (top_le_iff.mp (htop.ge.trans Ideal.map_comap_le))

/-- **Every ideal of `𝒪_S` is extended from `R`.** -/
theorem map_comap_eq (I : Ideal (S.integer K)) :
    Ideal.map (algebraMap R (S.integer K)) (I.comap (algebraMap R (S.integer K))) = I := by
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  set f := algebraMap R (S.integer K) with hf
  set J' := Ideal.map f (I.comap f) with hJ'
  have coeval (r : R) : ((f r : S.integer K) : K) = algebraMap R K r := by
    rw [IsScalarTower.algebraMap_apply R (S.integer K) K]; rfl
  -- for a denominator `d` of `x`, the product `f d * x` is extended from `R` and lies in `I`
  have key (d : R) (hd : d ∈ denomIdeal K (x : K)) : f d * x ∈ J' := by
    rw [mem_denomIdeal_iff] at hd
    obtain ⟨s, hs⟩ := hd
    have hfx : f d * x = f s := by
      apply Subtype.val_injective
      rw [Subalgebra.coe_mul, coeval d, coeval s, hs]
    rw [hfx]
    exact Ideal.mem_map_of_mem f (show f s ∈ I from hfx ▸ I.mul_mem_left _ hx)
  -- the elements `r` with `r * x ∈ J'` form an ideal containing the extension of `denomIdeal`
  let K' : Ideal (S.integer K) :=
    { carrier := {r | r * x ∈ J'}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by simpa [add_mul] using J'.add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        simpa only [smul_eq_mul, Set.mem_ofPred_eq, mul_assoc] using J'.mul_mem_left c ha }
  have hsub : Ideal.map f (denomIdeal K (x : K)) ≤ K' := Ideal.map_le_iff_le_comap.mpr key
  have hmtop : Ideal.map f (denomIdeal K (x : K)) = ⊤ := map_denomIdeal_eq_top K S x.property
  have h1 : (1 : S.integer K) * x ∈ J' := hsub (hmtop.ge Submodule.mem_top)
  simpa using h1

/-
### The Dedekind property
-/

/-- The ring of `S`-integers is Noetherian: every ideal is extended from the Noetherian
ring `R` by `map_comap_eq`. -/
private instance isNoetherianRing : IsNoetherianRing (S.integer K) := by
  refine (isNoetherianRing_iff_ideal_fg _).mpr fun I ↦ ?_
  rw [← map_comap_eq K S I]
  exact Ideal.FG.map (IsNoetherian.noetherian (R := R) (I.comap (algebraMap R (S.integer K))))
    (algebraMap R (S.integer K))

/-- The contraction to `R` of a nonzero prime of `𝒪_S` is a nonzero prime: if it were zero, the
prime would be `map ⊥ = ⊥` by `map_comap_eq`. -/
lemma comap_ne_bot {P : Ideal (S.integer K)} (hP : P ≠ ⊥) :
    P.comap (algebraMap R (S.integer K)) ≠ ⊥ := by
  intro h0
  exact hP (by rw [← map_comap_eq K S P, h0, Ideal.map_bot])

/-- The ring of `S`-integers has Krull dimension at most `1`: the contraction to `R` of a
nonzero prime is maximal, and equalities of ideals lift back through `map_comap_eq`. -/
private instance dimensionLEOne : Ring.DimensionLEOne (S.integer K) := by
  refine ⟨fun {P} hP hPp ↦ ?_⟩
  set f := algebraMap R (S.integer K) with hf
  -- pass to a maximal ideal `M` above `P` and compare contractions in `R`
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hPp.ne_top
  have hcP : P.comap f ≠ ⊥ := comap_ne_bot K S hP
  have hMne : M ≠ ⊥ := fun h ↦ hP (le_bot_iff.mp (h ▸ hPM))
  have hcM : M.comap f ≠ ⊥ := comap_ne_bot K S hMne
  -- both contractions are maximal in `R`, and one contains the other, so they are equal
  have hcPmax : (P.comap f).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hcP (hPp.comap f)
  have hcMprime : (M.comap f).IsPrime := hM.isPrime.comap f
  have heq : P.comap f = M.comap f :=
    hcPmax.eq_of_le hcMprime.ne_top (Ideal.comap_mono hPM)
  -- lift the equality back through `map_comap_eq`
  rwa [← map_comap_eq K S P, heq, map_comap_eq K S M]

/-- **The ring of `S`-integers of a Dedekind domain is a Dedekind domain.** -/
private instance isDedekindDomain : IsDedekindDomain (S.integer K) where

/-
### The height one spectrum

The primes of `𝒪_S` are the primes `v ∉ S`, via `v ↦ 𝒪_S ∩ v`. Under this correspondence the
`v`-adic valuation of `𝒪_S` is the restriction of the `v`-adic valuation of `R`, so the Selmer
group of `𝒪_S` relative to `∅` is the Selmer group of `R` relative to `S`.
-/

/-- For `v ∉ S`, the extension of `v` to `𝒪_S` is a proper ideal: it is contained in the proper
ideal of `S`-integers with `v`-valuation `< 1` (which does not contain `1`). -/
lemma map_asIdeal_ne_top {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊤ := by
  set f := algebraMap R (S.integer K) with hf
  have coeval (r : R) : ((f r : S.integer K) : K) = algebraMap R K r := by
    rw [IsScalarTower.algebraMap_apply R (S.integer K) K]; rfl
  let 𝔪 : Ideal (S.integer K) :=
    { carrier := {x | v.valuation K (x : K) < 1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, Subalgebra.coe_add]
        exact lt_of_le_of_lt ((v.valuation K).map_add _ _) (max_lt ha hb)
      smul_mem' := fun c {a} ha ↦ by
        have hc : v.valuation K (c : K) ≤ 1 := c.property v hv
        rw [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul]
        calc v.valuation K (c : K) * v.valuation K (a : K)
            ≤ 1 * v.valuation K (a : K) := by gcongr
          _ = v.valuation K (a : K) := one_mul _
          _ < 1 := ha }
  have hle : Ideal.map f v.asIdeal ≤ 𝔪 :=
    Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      show v.valuation K ((f a : S.integer K) : K) < 1
      rw [coeval]; exact (v.valuation_lt_one_iff_mem a).mpr ha
  intro htop
  have h1 : v.valuation K ((1 : S.integer K) : K) < 1 := le_trans htop.ge hle Submodule.mem_top
  simp at h1

lemma comap_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).comap (algebraMap R (S.integer K)) =
      v.asIdeal := by
  set f := algebraMap R (S.integer K) with hf
  refine (v.isMaximal.eq_of_le ?_ Ideal.le_comap_map).symm
  rw [Ne, Ideal.comap_eq_top_iff]
  exact map_asIdeal_ne_top K S hv

lemma isMaximal_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).IsMaximal := by
  set f := algebraMap R (S.integer K) with hf
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (map_asIdeal_ne_top K S hv)
  have hcle : v.asIdeal ≤ M.comap f := (comap_map_asIdeal K S hv).ge.trans (Ideal.comap_mono hle)
  have hceq : M.comap f = v.asIdeal :=
    (v.isMaximal.eq_of_le (hM.isPrime.comap f).ne_top hcle).symm
  rwa [← map_comap_eq K S M, hceq] at hM

/-- The extension of `v` to `𝒪_S` is a nonzero ideal: `v` is nonzero and the map is injective. -/
lemma map_asIdeal_ne_bot {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊥ := by
  intro h
  refine v.ne_bot ?_
  rw [← comap_map_asIdeal K S hv, h,
    Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R (S.integer K))]

/-- The prime of `𝒪_S` above a prime `v ∉ S` of `R`: the extension of `v`. -/
private noncomputable def primeOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    HeightOneSpectrum (S.integer K) where
  asIdeal := Ideal.map (algebraMap R (S.integer K)) v.asIdeal
  isPrime := (isMaximal_map_asIdeal K S hv).isPrime
  ne_bot := map_asIdeal_ne_bot K S hv

@[simp] lemma primeOfNotMem_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (primeOfNotMem K S hv).asIdeal = Ideal.map (algebraMap R (S.integer K)) v.asIdeal :=
  rfl

/-- The prime of `R` below a prime `P` of `𝒪_S`. -/
private noncomputable def primeBelow (P : HeightOneSpectrum (S.integer K)) : HeightOneSpectrum R where
  asIdeal := P.asIdeal.comap (algebraMap R (S.integer K))
  isPrime := P.isPrime.comap _
  ne_bot := comap_ne_bot K S P.ne_bot

@[simp] lemma primeBelow_asIdeal (P : HeightOneSpectrum (S.integer K)) :
    (primeBelow K S P).asIdeal = P.asIdeal.comap (algebraMap R (S.integer K)) :=
  rfl

lemma primeBelow_notMem (P : HeightOneSpectrum (S.integer K)) : primeBelow K S P ∉ S := by
  intro hv
  have h1 := map_asIdeal_eq_top K S hv
  rw [primeBelow_asIdeal, map_comap_eq] at h1
  exact P.isPrime.ne_top h1

/-- The primes of `𝒪_S` are exactly the primes of `R` not in `S`. -/
private noncomputable def heightOneSpectrumEquiv :
    {v : HeightOneSpectrum R // v ∉ S} ≃ HeightOneSpectrum (S.integer K) where
  toFun v := primeOfNotMem K S v.property
  invFun P := ⟨primeBelow K S P, primeBelow_notMem K S P⟩
  left_inv v := Subtype.ext <| HeightOneSpectrum.ext <| comap_map_asIdeal K S v.property
  right_inv P := HeightOneSpectrum.ext <| map_comap_eq K S P.asIdeal

/-- For `v ∉ S`, the contraction of the extension of `v ^ n` is `v ^ n`: the contraction divides
`v ^ n`, so it is `v ^ j`; extending back gives `Pⱼ = Pₙ`, whence `j = n`. -/
lemma comap_map_pow {v : HeightOneSpectrum R} (hv : v ∉ S) (n : ℕ) :
    (Ideal.map (algebraMap R (S.integer K)) (v.asIdeal ^ n)).comap
        (algebraMap R (S.integer K)) = v.asIdeal ^ n := by
  set f := algebraMap R (S.integer K) with hf
  have hP0 : Ideal.map f v.asIdeal ≠ 0 := map_asIdeal_ne_bot K S hv
  have hPnu : ¬ IsUnit (Ideal.map f v.asIdeal) :=
    fun h ↦ map_asIdeal_ne_top K S hv (Ideal.isUnit_iff.mp h)
  refine le_antisymm ?_ Ideal.le_comap_map
  have hdvd : (Ideal.map f (v.asIdeal ^ n)).comap f ∣ v.asIdeal ^ n :=
    Ideal.dvd_iff_le.mpr Ideal.le_comap_map
  obtain ⟨j, -, hassoc⟩ := (dvd_prime_pow v.prime n).mp hdvd
  rw [associated_iff_eq] at hassoc
  have hmapQ : Ideal.map f ((Ideal.map f (v.asIdeal ^ n)).comap f) =
      Ideal.map f (v.asIdeal ^ n) := map_comap_eq K S _
  rw [hassoc, Ideal.map_pow, Ideal.map_pow] at hmapQ
  rw [hassoc, (pow_inj_of_not_isUnit hPnu hP0).mp hmapQ]

/-- For `v ∉ S`, the `Pᵥ`-adic valuation on `R` (computed in `𝒪_S`) is the `v`-adic valuation:
the two chains of prime powers `v ^ k` and `Pᵥ ^ k` have matching membership. -/
lemma intValuationDef_map {v : HeightOneSpectrum R} (hv : v ∉ S) (a : R) :
    (primeOfNotMem K S hv).intValuationDef (algebraMap R (S.integer K) a) =
      v.intValuationDef a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hfa : algebraMap R (S.integer K) a ≠ 0 := fun h ↦ ha
    (FaithfulSMul.algebraMap_injective R (S.integer K)
      (h.trans (map_zero (algebraMap R (S.integer K))).symm))
  have hmem (k : ℕ) : a ∈ v.asIdeal ^ k ↔
      algebraMap R (S.integer K) a ∈ (primeOfNotMem K S hv).asIdeal ^ k := by
    rw [primeOfNotMem_asIdeal, ← Ideal.map_pow, ← Ideal.mem_comap, comap_map_pow K S hv]
  suffices h : Associates.count (Associates.mk (primeOfNotMem K S hv).asIdeal)
        (Associates.mk (Ideal.span {algebraMap R (S.integer K) a})).factors =
      Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {a})).factors by
    rw [v.intValuationDef_if_neg ha, (primeOfNotMem K S hv).intValuationDef_if_neg hfa, h]
  refine Nat.le_antisymm ?_ ?_
  · exact (v.le_count_iff ha _).mpr
      ((hmem _).mpr (((primeOfNotMem K S hv).le_count_iff hfa _).mp le_rfl))
  · exact ((primeOfNotMem K S hv).le_count_iff hfa _).mpr
      ((hmem _).mp ((v.le_count_iff ha _).mp le_rfl))

/-- The valuation of `𝒪_S` at the prime above `v` is the valuation of `R` at `v`. -/
lemma valuation_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S}) (x : K) :
    (heightOneSpectrumEquiv K S v).valuation K x = (v : HeightOneSpectrum R).valuation K x := by
  have hR (a : R) : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
      (v : HeightOneSpectrum R).valuation K (algebraMap R K a) := by
    have e1 : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
        (primeOfNotMem K S v.property).intValuationDef (algebraMap R (S.integer K) a) := by
      rw [IsScalarTower.algebraMap_apply R (S.integer K) K a,
        HeightOneSpectrum.valuation_of_algebraMap]; rfl
    rw [e1, intValuationDef_map K S v.property a, HeightOneSpectrum.valuation_of_algebraMap]; rfl
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, map_div₀, hR a, hR b]

/-
### The class group
-/

/-- `𝒪_S` is torsion-free over `R`, as `R` embeds into it. -/
private instance : Module.IsTorsionFree R (S.integer K) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  exact FaithfulSMul.algebraMap_injective R (S.integer K)

/-- Extension of ideals `Cl(R) → Cl(𝒪_S)` is surjective: every ideal of `𝒪_S` is extended from
`R` (`map_comap_eq`). -/
lemma extendedHom_surjective :
    Function.Surjective (ClassGroup.extendedHom R (S.integer K)) := by
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hI : (I : Ideal (S.integer K)) ≠ ⊥ := by
    have := I.2; rwa [mem_nonZeroDivisors_iff_ne_zero] at this
  refine ⟨ClassGroup.mk0 ⟨(I : Ideal (S.integer K)).comap (algebraMap R (S.integer K)),
    mem_nonZeroDivisors_iff_ne_zero.mpr (comap_ne_bot K S hI)⟩, ?_⟩
  rw [ClassGroup.extendedHom_mk0]
  exact congrArg _ (Subtype.ext (map_comap_eq K S _))

/-- The class group of `𝒪_S` is finite as soon as that of `R` is, being a quotient of it. -/
private instance finite_classGroup [Finite (ClassGroup R)] : Finite (ClassGroup (S.integer K)) :=
  .of_surjective _ (extendedHom_surjective K S)

end IsDedekindDomain.SInteger

end
/- ===== end EllipticCurves/Mathlib/SIntegers.lean ===== -/

/- ===== begin EllipticCurves/Mathlib/SelmerGroup.lean (EllipticCurves @ c4c72f486112) ===== -/
section

/-
# Finiteness of Selmer groups

Let `R` be a Dedekind domain with fraction field `K`, let `S` be a set of primes of `R` and let
`n` be a positive integer. `Mathlib.RingTheory.DedekindDomain.SelmerGroup` defines the Selmer
group `K(S,n) ≤ Kˣ/(Kˣ)ⁿ` as the classes whose `v`-adic valuation is divisible by `n` for all
`v ∉ S`, and records as a `TODO` both the maps in the fundamental exact sequence and the
finiteness of `K(S,n)`. This file supplies them, and deduces the finiteness of the Selmer group
of a finite étale `K`-algebra, which is what the proof of the Weak Mordell-Weil theorem
(`EllipticCurves.WeakMordellWeil`, Step 7) needs.

## The hypotheses

The finiteness of `K(S,n)` is *not* automatic for a general Dedekind domain: it fails already for
`R = K` a field with `Kˣ` not `n`-divisible-of-finite-index. The fundamental exact sequence
```
1 → 𝒪_S(K)ˣ / (𝒪_S(K)ˣ)ⁿ → K(S,n) → Cl_S(R)[n] → 1
```
shows that the two things one needs are

* the `S`-unit group `Set.unit S K` is finitely generated, and
* the `S`-class group `Cl_S(R)` is finite.

Each of these follows from the corresponding statement for `S = ∅` together with `S` being finite:
`Cl_S(R)` is by construction a quotient of `Cl(R)`, and `𝒪_S(K)ˣ` is an extension of a subgroup
of the free abelian group `ℤ^S` by `Rˣ`. So the weakest reasonable hypotheses, and the ones used
below, are

* `[Finite (ClassGroup R)]`,
* `[Group.FG Rˣ]`,
* `S.Finite`, and
* `[NeZero n]`.

For `R` the ring of integers of a number field, the first is the class number theorem
(`Fintype (ClassGroup (𝓞 K))`) and the second is Dirichlet's unit theorem
(`Monoid.FG (𝓞 K)ˣ`), both in Mathlib; see the section `NumberField` at the end. Nothing here
needs `R` to be of *arithmetic* type beyond these two properties, and in particular the results
apply verbatim to the ring of integers of a function field.

Note that `[NeZero n]` cannot be dropped: `K(S,0) = Kˣ`.

## Implementation

The `S`-class group is realized as `ClassGroup (S.integer K)`, the class group of the ring
`𝒪_S = Set.integer S K` of `S`-integers, which `EllipticCurves.Mathlib.SIntegers` shows to be a
Dedekind domain
with fraction field `K`, height one spectrum `{v | v ∉ S}` (valuation-compatibly) and finite
class group whenever `Cl(R)` is finite. Via this dictionary the Selmer condition on a class
`u(Kˣ)ⁿ ∈ K(S,n)` says exactly that the principal fractional ideal `(u)` of `𝒪_S` has all its
valuations divisible by `n` (`mem_selmerGroup_iff_unitsNDivisible`), so the `n`-th-root class
map of `EllipticCurves.Mathlib.FractionalIdeal` (`FractionalIdeal.nthRootClass`, built from the
isomorphism of
the group of fractional ideals with the free abelian group on the primes) descends to the
right-hand map `toSClassGroup : K(S,n) →* Cl(𝒪_S)` of the fundamental exact sequence.

Note that `toSClassGroup` is *not* surjective onto `Cl(𝒪_S)` in general: its image is the
`n`-torsion subgroup (`range_toSClassGroup`), as the sequence above says.

## Main definitions

* `IsDedekindDomain.sUnitValuation`: the tuple of `v`-adic valuations of an `S`-unit,
  for `v ∈ S`.
* `IsDedekindDomain.sUnitToSelmer` and `IsDedekindDomain.sUnitModPowToSelmer`: the left-hand map
  of the fundamental exact sequence.
* `IsDedekindDomain.toSClassGroup`: the right-hand map of the fundamental exact sequence.
* `IsDedekindDomain.selmerGroupPi` and `IsDedekindDomain.selmerGroupOfEquiv`: the Selmer group of
  a finite étale algebra, presented through a decomposition into fields.

## Main statements

* `IsDedekindDomain.fg_sUnit`: finite generation of the `S`-unit group, and `finrank_sUnit`:
  its rank is `rank Rˣ + |S|` when moreover the class group of `R` is finite.
* `IsDedekindDomain.ker_toSClassGroup`: exactness of the fundamental sequence in the middle.
* `IsDedekindDomain.range_toSClassGroup`: exactness on the right; the image is the `n`-torsion
  of the class group.
* `IsDedekindDomain.finite_selmerGroup`: **the main result**, `K(S,n)` is finite.
* `IsDedekindDomain.finite_selmerGroupOfEquiv`: the Selmer group of a finite étale algebra is
  finite.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal

open scoped nonZeroDivisors

/-
### Quotients of finitely generated commutative groups
-/

/-- A commutative group is finitely generated iff it is finitely generated as a `ℤ`-module. -/
theorem Module.finite_int_additive (G : Type*) [CommGroup G] [Group.FG G] :
    Module.Finite ℤ (Additive G) :=
  Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr ‹_›)

/-- A commutative group that is finitely generated as a `ℤ`-module is finitely generated as a
group; converse direction of `Module.finite_int_additive`. -/
theorem Group.fg_of_module_finite_int {G : Type*} [CommGroup G]
    (h : Module.Finite ℤ (Additive G)) : Group.FG G :=
  AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp h)

/-- A subgroup of a finitely generated commutative group is finitely generated, as `ℤ` is a
Noetherian ring. (The proof passes through `Additive G`, so `to_additive` cannot translate it;
an additive version would have to be stated by hand.) -/
theorem Subgroup.fg_of_commGroup_fg {G : Type*} [CommGroup G] [Group.FG G] (H : Subgroup G) :
    Group.FG H :=
  have : Module.Finite ℤ (Additive G) := Module.finite_int_additive G
  Group.fg_of_module_finite_int <| Module.Finite.iff_fg.mpr <|
    IsNoetherian.noetherian (R := ℤ) (AddSubgroup.toIntSubmodule H.toAddSubgroup)

/-- An extension of finitely generated groups is finitely generated: if the kernel and the range
of `φ : G →* H` are finitely generated, then so is `G`. Generators: preimages of generators of
the range together with generators of the kernel. -/
theorem Group.fg_of_fg_ker_of_fg_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hker : Group.FG φ.ker) (hrange : Group.FG φ.range) : Group.FG G := by
  obtain ⟨T, hT, hTfin⟩ := Group.fg_iff.mp hrange
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hker
  set σ : φ.range → G := Function.surjInv φ.rangeRestrict_surjective with hσ
  set U : Set G := σ '' T ∪ (φ.ker.subtype '' S) with hU
  refine Group.fg_iff.mpr ⟨U, ?_, (hTfin.image σ).union (hSfin.image _)⟩
  -- the kernel is contained in the closure of `U`
  have hkerle : φ.ker ≤ Subgroup.closure U := by
    calc φ.ker = (⊤ : Subgroup φ.ker).map φ.ker.subtype := by
          rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
      _ = (Subgroup.closure S).map φ.ker.subtype := by rw [hS]
      _ = Subgroup.closure (φ.ker.subtype '' S) := MonoidHom.map_closure ..
      _ ≤ Subgroup.closure U := Subgroup.closure_mono Set.subset_union_right
  -- the closure of `U` surjects onto the range
  have hmap : (Subgroup.closure U).map φ.rangeRestrict = ⊤ := by
    rw [eq_top_iff, ← hT]
    refine (Subgroup.closure_mono ?_).trans_eq (MonoidHom.map_closure ..).symm
    intro t ht
    exact ⟨σ t, Set.mem_union_left _ ⟨t, ht, rfl⟩, Function.surjInv_eq _ t⟩
  -- conclude via `comap_map_eq`
  have h := Subgroup.comap_map_eq φ.rangeRestrict (Subgroup.closure U)
  rw [hmap, Subgroup.comap_top, MonoidHom.ker_rangeRestrict,
    sup_eq_left.mpr hkerle] at h
  exact h.symm

/-- A finitely generated commutative group of finite exponent is finite. -/
theorem CommGroup.finite_of_fg_of_pow_eq_one {G : Type*} [CommGroup G] [Group.FG G] (n : ℕ)
    [NeZero n] (hn : ∀ x : G, x ^ n = 1) : Finite G := by
  let _ : Module (ZMod n) (Additive G) := AddCommGroup.zmodModule (n := n) hn
  have h₁ : Module.Finite ℤ (Additive G) :=
    Module.Finite.iff_addGroup_fg.mpr (by rwa [AddGroup.fg_iff_mul_fg])
  have h₂ : Module.Finite (ZMod n) (Additive G) :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod n) (Additive G)
  have := Module.finite_of_finite (ZMod n) (M := Additive G)
  exact Finite.of_equiv _ (Additive.toMul (α := G))

/-- The group of `n`-th power classes of a finitely generated commutative group is finite. -/
theorem CommGroup.finite_modPow {G : Type*} [CommGroup G] [Group.FG G] (n : ℕ) [NeZero n] :
    Finite (G ⧸ (powMonoidHom n : G →* G).range) := by
  have : Group.FG (G ⧸ (powMonoidHom n : G →* G).range) :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
  refine finite_of_fg_of_pow_eq_one n fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g => exact (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-
### `S`-units

`Set.unit S K` is the subgroup of `x : Kˣ` with `v x = 1` for all `v ∉ S`. Sending `x` to its
tuple of valuations at the primes *in* `S` gives a homomorphism to `ℤ^S` whose kernel is the
group of `∅`-units, i.e. `Rˣ`. When `S` is finite this exhibits `Set.unit S K` as an extension
of a subgroup of a free abelian group of finite rank by `Rˣ`.
-/

variable (S : Set (HeightOneSpectrum R))

/-- The tuple of `v`-adic valuations of an `S`-unit at the primes `v ∈ S`. -/
private noncomputable def sUnitValuation : S.unit K →* (S → Multiplicative ℤ) where
  toFun x v := (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ)
  map_one' := funext fun _ ↦ map_one _
  map_mul' x y := by simp only [Subgroup.coe_mul, map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x : S.unit K) (v : S) :
    sUnitValuation K S x v = (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ) :=
  rfl

/-- The kernel of `sUnitValuation` consists of the `∅`-units, i.e. of the units of `R`. -/
theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_, fun hx v ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simpa using (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mp (hx ⟨v, hv⟩)
    · exact x.property v hv
  · exact (v.1.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by
      simpa using hx v.1 (Set.notMem_empty _))

variable (R) in
/-- The `∅`-units of `K` are the units of `R`. -/
private noncomputable def unitsEquivEmptyUnit : Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K :=
  let e₁ : R ≃ₐ[R] (⊥ : Subalgebra R K) :=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂ : (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K :=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm

/-- **Dirichlet's `S`-unit theorem**, weak form: if `Rˣ` is finitely generated and `S` is finite,
then the group of `S`-units is finitely generated.

The map `sUnitValuation` has finitely generated image (a subgroup of the free abelian group
`ℤ^S` of finite rank) and kernel isomorphic to `Rˣ` (`ker_sUnitValuation`,
`unitsEquivEmptyUnit`), and an extension of a finitely generated group by a finitely generated
group is finitely generated. -/
theorem fg_sUnit [Group.FG Rˣ] (hS : S.Finite) : Group.FG (S.unit K) := by
  have : Finite S := hS.to_subtype
  refine Group.fg_of_fg_ker_of_fg_range (sUnitValuation K S) ?_ (Subgroup.fg_of_commGroup_fg _)
  rw [ker_sUnitValuation]
  have : Group.FG ((∅ : Set (HeightOneSpectrum R)).unit K) :=
    Group.fg_of_surjective (f := (unitsEquivEmptyUnit R K).toMonoidHom)
      (unitsEquivEmptyUnit R K).surjective
  have hle : (∅ : Set (HeightOneSpectrum R)).unit K ≤ S.unit K := Set.unit_mono S.empty_subset
  exact Group.fg_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle).symm.surjective

/-
### The fundamental exact sequence
-/

variable (S : Set (HeightOneSpectrum R)) (n : ℕ)

/-- The class of an `S`-unit lies in the Selmer group `K(S,n)`. -/
private noncomputable def sUnitToSelmer : S.unit K →* selmerGroup (K := K) (S := S) (n := n) where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ), fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    have : v.valuationOfNeZero (x : Kˣ) = 1 :=
      (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by rw [x.property v hv, WithZero.coe_one])
    simp [this]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The left-hand map of the fundamental exact sequence: an `S`-unit modulo `n`-th powers of
`S`-units maps to the Selmer group `K(S,n)`. -/
private noncomputable def sUnitModPowToSelmer :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →*
      selmerGroup (K := K) (S := S) (n := n) :=
  QuotientGroup.lift _ (sUnitToSelmer K S n) <| by
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

@[simp]
lemma range_sUnitModPowToSelmer :
    (sUnitModPowToSelmer K S n).range = (sUnitToSelmer K S n).range := by
  ext
  exact ⟨by rintro ⟨y, rfl⟩; induction y using QuotientGroup.induction_on with
    | H y => exact ⟨y, rfl⟩, fun ⟨y, hy⟩ ↦ ⟨QuotientGroup.mk y, hy⟩⟩

/-- Transport of the integer-valued valuation along the spectrum correspondence between the
primes of `R` off `S` and the primes of `𝒪_S`. -/
lemma SInteger.valuationOfNeZero_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S})
    (u : Kˣ) : (SInteger.heightOneSpectrumEquiv K S v).valuationOfNeZero u
      = (v : HeightOneSpectrum R).valuationOfNeZero u := by
  rw [← WithZero.coe_inj,
    show ((_ : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = _ from
      HeightOneSpectrum.valuationOfNeZero_eq _ u, HeightOneSpectrum.valuationOfNeZero_eq,
    SInteger.valuation_heightOneSpectrumEquiv K S v (u : K)]

/-- The class of `u` lies in the Selmer group `K(S,n)` exactly when
the principal fractional ideal `(u)` of the `S`-integers is `n`-divisible. -/
lemma mem_selmerGroup_iff_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Units.modPow K n) ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      u ∈ unitsNDivisible (S.integer K) K n := by
  have lhs : (QuotientGroup.mk u : Units.modPow K n) ∈
        selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      ∀ v ∉ S, (n : ℤ) ∣ Multiplicative.toAdd
        ((v : HeightOneSpectrum R).valuationOfNeZero u) :=
    forall₂_congr fun v _ ↦ HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff v n u
  have rhs : u ∈ unitsNDivisible (S.integer K) K n ↔
      ∀ w : HeightOneSpectrum (S.integer K),
        (n : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
    refine forall_congr' fun w ↦ ?_
    rw [toAdd_valuationOfNeZero, Int.dvd_neg]
    show (n : ℤ) ∣ count K w ((toPrincipalIdeal (S.integer K) K u :
      (FractionalIdeal (S.integer K)⁰ K)ˣ) : FractionalIdeal (S.integer K)⁰ K) ↔ _
    rw [coe_toPrincipalIdeal]
  rw [lhs, rhs]
  constructor
  · intro h w
    rw [show w = SInteger.heightOneSpectrumEquiv K S
        ((SInteger.heightOneSpectrumEquiv K S).symm w) from
        ((SInteger.heightOneSpectrumEquiv K S).apply_symm_apply w).symm,
      SInteger.valuationOfNeZero_heightOneSpectrumEquiv]
    exact h _ ((SInteger.heightOneSpectrumEquiv K S).symm w).property
  · intro h v hv
    have := h (SInteger.heightOneSpectrumEquiv K S ⟨v, hv⟩)
    rwa [SInteger.valuationOfNeZero_heightOneSpectrumEquiv] at this

/-- The surjection from the `n`-divisible units onto the Selmer group. -/
private noncomputable def selmerGroupFromUnits :
    unitsNDivisible (S.integer K) K n →* selmerGroup (R := R) (K := K) (S := S) (n := n) :=
  ((QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).comp
    (unitsNDivisible (S.integer K) K n).subtype).codRestrict _
      (fun u ↦ (mem_selmerGroup_iff_unitsNDivisible K S n (u : Kˣ)).mpr u.2)

lemma selmerGroupFromUnits_surjective :
    Function.Surjective (selmerGroupFromUnits K S n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u =>
    exact ⟨⟨u, (mem_selmerGroup_iff_unitsNDivisible K S n u).mp hc⟩, rfl⟩

/-- The kernel of `selmerGroupFromUnits` is contained in that of the `n`-th-root class map:
an `n`-th power has principal `n`-th root. -/
lemma ker_selmerGroupFromUnits_le [NeZero n] :
    (selmerGroupFromUnits K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have : (QuotientGroup.mk (u : Kˣ) : Units.modPow K n) = 1 := congrArg Subtype.val hu
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp this
  exact (nthRootClass_eq_one_iff _ _ (NeZero.ne n) u).mpr ⟨1, w, by
    rw [map_one, one_mul]; exact hw⟩

/-- The right-hand map of the fundamental exact sequence: a Selmer class is sent to the ideal
class of the `n`-th root of the principal ideal `(u)` of any representative `u`, in the class
group of the ring of `S`-integers. Obtained by descending `FractionalIdeal.nthRootClass` along
`selmerGroupFromUnits`. -/
private noncomputable def toSClassGroup [NeZero n] :
    selmerGroup (R := R) (K := K) (S := S) (n := n) →* ClassGroup (S.integer K) :=
  (QuotientGroup.lift _ (nthRootClass (S.integer K) K n)
      (ker_selmerGroupFromUnits_le K S n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm.toMonoidHom

lemma toSClassGroup_selmerGroupFromUnits [NeZero n] (u : unitsNDivisible (S.integer K) K n) :
    toSClassGroup K S n (selmerGroupFromUnits K S n u) =
      nthRootClass (S.integer K) K n u := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm (selmerGroupFromUnits K S n u) =
        QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [toSClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk']

lemma coe_unitEquivUnitsInteger_symm (a : (S.integer K)ˣ) :
    ((S.unitEquivUnitsInteger K).symm a : Kˣ) =
      Units.map (algebraMap (S.integer K) K : S.integer K →* K) a := by
  apply Units.ext
  rw [Set.unitEquivUnitsInteger_symm_apply_coe]
  rfl

/-- Exactness of the fundamental exact sequence in the middle: a Selmer class has trivial
`n`-th-root ideal class exactly when it is represented by an `S`-unit. -/
theorem ker_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).ker = (sUnitToSelmer K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
  rw [MonoidHom.mem_ker, toSClassGroup_selmerGroupFromUnits,
    nthRootClass_eq_one_iff _ _ (NeZero.ne n)]
  constructor
  · intro ⟨a, w, hw⟩
    refine ⟨(S.unitEquivUnitsInteger K).symm a, Subtype.ext ?_⟩
    show (QuotientGroup.mk _ : Units.modPow K n) = QuotientGroup.mk (u : Kˣ)
    have hwn : (QuotientGroup.mk (w ^ n) : Units.modPow K n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
    rw [coe_unitEquivUnitsInteger_symm, ← hw, QuotientGroup.mk_mul, hwn]
    exact (mul_one _).symm
  · intro ⟨s, hs⟩
    have hcoe : (QuotientGroup.mk (s : Kˣ) : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) :=
      congrArg Subtype.val hs
    obtain ⟨w, hw⟩ := QuotientGroup.eq.mp hcoe
    refine ⟨S.unitEquivUnitsInteger K s, w, ?_⟩
    have hmap : Units.map (algebraMap (S.integer K) K : S.integer K →* K)
        (S.unitEquivUnitsInteger K s) = (s : Kˣ) := by
      rw [← coe_unitEquivUnitsInteger_symm, MulEquiv.symm_apply_apply]
    rw [powMonoidHom_apply] at hw
    rw [hmap, hw]
    group

/-
### Finiteness
-/

variable (R) in
/-- **The Selmer group `K(S,n)` is finite**, provided that the class group of `R` is finite, that
`Rˣ` is finitely generated, that `S` is finite and that `n ≠ 0`.

The image of `sUnitModPowToSelmer` is finite, since its source is the quotient of a finitely
generated commutative group (`fg_sUnit`) by its `n`-th powers (`CommGroup.finite_modPow`).
By `ker_toSClassGroup` that image is the kernel of `toSClassGroup`, whose target
`ClassGroup (S.integer K)` is finite by `SInteger.finite_classGroup`. -/
theorem finite_selmerGroup [Finite (ClassGroup R)] [Group.FG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) := by
  have := fg_sUnit K S hS
  have hker : Finite (toSClassGroup K S n).ker := by
    rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    have := CommGroup.finite_modPow (G := S.unit K) n
    exact Finite.Set.finite_range _
  have hquot : Finite (selmerGroup (K := K) (S := S) (n := n) ⧸ (toSClassGroup K S n).ker) :=
    .of_injective _ (QuotientGroup.kerLift_injective (toSClassGroup K S n))
  exact Finite.of_subgroup_quotient (toSClassGroup K S n).ker

/-
### Number fields

For the ring of integers of a number field both hypotheses are theorems of Mathlib, so the
finiteness of `K(S,n)` holds for every finite `S` and every `n ≠ 0`.
-/

section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)

/-- **Dirichlet's unit theorem**, `Group.FG` version: the unit group of the ring of integers of
a number field is finitely generated. -/
private instance instGroupFGUnitsRingOfIntegers : Group.FG (𝓞 F)ˣ :=
  Group.fg_iff_monoid_fg.mpr inferInstance

/-- The Selmer group `K(S,n)` of a number field is finite for `S` finite and `n ≠ 0`. -/
theorem finite_selmerGroup_of_numberField [NeZero n] (hS : S.Finite) :
    Finite (selmerGroup (K := F) (S := S) (n := n)) :=
  finite_selmerGroup (𝓞 F) F S n hS

end NumberField

end IsDedekindDomain

end
/- ===== end EllipticCurves/Mathlib/SelmerGroup.lean ===== -/

/- ===== glue (written for this file) ===== -/

/-- The base change of an elliptic curve is elliptic. Mathlib states this for `W.map f`;
`W.baseChange A` is `W.map (algebraMap R A)` by definition. -/
private instance WeierstrassCurve.isElliptic_baseChange_of_isElliptic {R : Type*} {A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] (W : WeierstrassCurve R) [W.IsElliptic] :
    (W.baseChange A).IsElliptic :=
  inferInstanceAs (W.map (algebraMap R A)).IsElliptic

/- ===== begin statements/wp-birch-and-swinnerton-dyer-conjecture.lean (local BSD library) ===== -/
section

/-
# Birch and Swinnerton-Dyer conjecture

Source: https://en.wikipedia.org/wiki/Birch_and_Swinnerton-Dyer_conjecture
Credit: @carterleffen

We use the strong form for elliptic curves over number fields from the introduction.
The displayed formula in the article is its specialization to the rationals.
For a general number field we use the relative height and discriminant conventions of
Dokchitser and Dokchitser, Ann. of Math. 172 (2010), Conjecture 2.1.

The period, Tamagawa factors and height pairing are adapted from google-deepmind/formal-conjectures
at 9097e2f90e66, copyright 2026 The Formal Conjectures Authors and The Tau Ceti contributors,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

namespace OMA.S_wp_birch_and_swinnerton_dyer_conjecture

open WeierstrassCurve NumberField IsDedekindDomain
open scoped Classical

noncomputable section

variable {K : Type*} [Field K]

/-- A global 1-cocycle becomes a coboundary with coefficients in the geometric points
over the completion V. The compatibility equation expresses restriction of a local
Galois automorphism along the chosen embedding of algebraic closures. -/
private def locallyTrivial (E : Affine K)
    (c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)))
    (V : Type*) [Field V] [Algebra K V] : Prop :=
  ∀ j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V,
    ∃ P : Affine.Point (E⁄(AlgebraicClosure V)),
      ∀ (τ : Field.absoluteGaloisGroup V) (σ : Field.absoluteGaloisGroup K),
        (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Affine.Point.map (W' := E) j (c σ) =
            Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom P - P

/-- Continuous cocycles that split at every place. Continuity into the discrete
group of geometric points means that each fibre is open. -/
private def locallyTrivialCocycles [NumberField K] (E : Affine K) :=
  {c : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)) //
    (∀ P, IsOpen {σ | c σ = P}) ∧
    (∀ σ τ, c (σ * τ) = c σ + Affine.Point.map (W' := E) σ.toAlgHom (c τ)) ∧
    (∀ v : InfinitePlace K, locallyTrivial E c v.Completion) ∧
    (∀ v : HeightOneSpectrum (𝓞 K), locallyTrivial E c (v.adicCompletion K))}

/-- The underlying set of the Tate–Shafarevich group. Two locally trivial cocycles
represent the same class precisely when their difference is a global coboundary. -/
private def sha [NumberField K] (E : Affine K) :=
  Quot fun c d : locallyTrivialCocycles E ↦ ∃ P : Affine.Point (E⁄(AlgebraicClosure K)),
    ∀ σ, c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P

end

end OMA.S_wp_birch_and_swinnerton_dyer_conjecture

end
/- ===== end statements/wp-birch-and-swinnerton-dyer-conjecture.lean ===== -/

/- ===== begin BSD/ShaTorsion.lean (local BSD library) ===== -/
section

/-
# Torsion of the locally trivial Galois cohomology classes

A continuous cocycle into the discrete geometric point group has finite image.
The twisted Galois action permutes that image. Summing its elements produces a
coboundary witness for the multiple of the cocycle by its image cardinality.
-/

namespace BSDResearch

noncomputable section

open scoped Classical
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

/-- Multiplication of a cocycle, retaining its trivializations over every completion. -/
private def multipleCocycle (n : ℕ) (c : locallyTrivialCocycles E) : locallyTrivialCocycles E := by
  refine ⟨fun σ ↦ n • c.val σ, ?_, ?_, ?_, ?_⟩
  · exact ((IsLocallyConstant.iff_isOpen_fiber.mpr c.property.1).comp (n • ·)).isOpen_fiber
  · intro σ τ
    simp [c.property.2.1, nsmul_add]
  · intro v j
    obtain ⟨P, hP⟩ := c.property.2.2.1 v j
    exact ⟨n • P, fun τ σ h ↦ by simp [hP τ σ h, nsmul_sub]⟩
  · intro v j
    obtain ⟨P, hP⟩ := c.property.2.2.2 v j
    exact ⟨n • P, fun τ σ h ↦ by simp [hP τ σ h, nsmul_sub]⟩

private def zeroCocycle (E : Affine K) : locallyTrivialCocycles E := by
  refine ⟨fun _ ↦ 0, (IsLocallyConstant.const _).isOpen_fiber, by simp, ?_, ?_⟩
  all_goals exact fun _ _ ↦ ⟨0, by simp⟩

private def shaZero (E : Affine K) : sha E := Quot.mk _ (zeroCocycle E)

/-- The operation on the submitted quotient induced by pointwise multiplication. -/
private def shaMultiple (n : ℕ) : sha E → sha E := by
  refine Quot.map (multipleCocycle n) ?_
  rintro c d ⟨P, hP⟩
  refine ⟨n • P, fun σ ↦ ?_⟩
  change n • c.val σ - n • d.val σ = _
  rw [← nsmul_sub, hP, nsmul_sub, map_nsmul]

end

end BSDResearch

end
/- ===== end BSD/ShaTorsion.lean ===== -/

/- ===== begin BSD/ShaDescent.lean (local BSD library) ===== -/
section

/- # Prime-order descent on the actual locally trivial cocycle quotient -/

namespace BSDResearch
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

/-- Equality in the public quotient has an actual global coboundary witness. -/
theorem sha_eq_iff (c d : locallyTrivialCocycles E) :
    (Quot.mk _ c : sha E) = Quot.mk _ d ↔
      ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ,
        c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P := by
  let S : Setoid (locallyTrivialCocycles E) := {
    r c d := ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      c.val σ - d.val σ = Affine.Point.map (W' := E) σ.toAlgHom P - P
    iseqv := {
      refl c := ⟨0,by simp⟩
      symm := by
        rintro c d ⟨P,h⟩
        exact ⟨-P,fun σ ↦ by rw [map_neg]; linear_combination (norm := abel) -(h σ)⟩
      trans := by
        rintro c d e ⟨P,hP⟩ ⟨Q,hQ⟩
        exact ⟨P+Q,fun σ ↦ by rw [map_add]; linear_combination (norm := abel) hP σ+hQ σ⟩ } }
  exact ⟨@Quotient.exact _ S c d,fun h ↦ Quot.sound h⟩

end BSDResearch

end
/- ===== end BSD/ShaDescent.lean ===== -/

/- ===== begin BSD/ShaKummer.lean (local BSD library) ===== -/
section

/- # Two-torsion representatives for locally trivial Galois cohomology -/

namespace BSDResearch
noncomputable section
open WeierstrassCurve NumberField
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

omit [NumberField K] in
private theorem coordinate_locallyConstant (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) := continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

omit [NumberField K] in
theorem geometricOrbit_locallyConstant (P : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦ Affine.Point.map (W' := E) σ.toAlgHom P) := by
  cases P with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(coordinate_locallyConstant x).eventually_eq σ,(coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

private theorem shift_local (c : locallyTrivialCocycles E) (Q : Affine.Point (E⁄(AlgebraicClosure K)))
    (V : Type*) [Field V] [Algebra K V] (hc : locallyTrivial E c.val V) :
    locallyTrivial E (fun σ ↦ c.val σ - (Affine.Point.map (W' := E) σ.toAlgHom Q - Q)) V := by
  intro j
  obtain ⟨P,hP⟩ := hc j
  refine ⟨P - Affine.Point.map (W' := E) j Q,fun τ σ h ↦ ?_⟩
  have he : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j := AlgHom.ext fun x ↦ (h x).symm
  simp only [map_sub,hP τ σ h,Affine.Point.map_map,he]
  abel

/-- Subtract a global coboundary, transporting the witnesses at every place. -/
private def shiftCocycle (c : locallyTrivialCocycles E) (Q : Affine.Point (E⁄(AlgebraicClosure K))) :
    locallyTrivialCocycles E := by
  refine ⟨fun σ ↦ c.val σ - (Affine.Point.map (W' := E) σ.toAlgHom Q - Q), ?_, ?_, ?_, ?_⟩
  · exact ((IsLocallyConstant.iff_isOpen_fiber.mpr c.property.1).comp₂
      (geometricOrbit_locallyConstant Q) (fun a b ↦ a - (b-Q))).isOpen_fiber
  · intro σ τ
    simp only [c.property.2.1,map_sub,Affine.Point.map_map]
    change _ - (Affine.Point.map (W' := E) (σ.toAlgHom.comp τ.toAlgHom) Q - Q) = _
    abel
  · exact fun v ↦ shift_local c Q _ (c.property.2.2.1 v)
  · exact fun v ↦ shift_local c Q _ (c.property.2.2.2 v)

end
end BSDResearch

end
/- ===== end BSD/ShaKummer.lean ===== -/

/- ===== begin BSD/LocalKummerRestriction.lean (local BSD library) ===== -/
section

/- # A vanishing local Kummer condition at divisible places -/
namespace BSDResearch
open WeierstrassCurve OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {E : Affine K} [E.IsElliptic] {V : Type*} [Field V] [Algebra K V]
private abbrev C (K : Type*) [Field K] := AlgebraicClosure K
private abbrev pts (E : Affine K) (F : Type*) [Field F] [Algebra K F] := Affine.Point (E⁄F)
private abbrev gmap {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra K B] (j : A →ₐ[K] B) :=
  Affine.Point.map (W' := E) j

omit [E.IsElliptic] in
private theorem local_fixed_descends (P : pts E (C V))
    (hf : ∀ τ : Gal(C V/V), gmap (τ.restrictScalars K).toAlgHom P=P) :
    ∃ Q : pts E V, gmap (IsScalarTower.toAlgHom K V (C V)) Q=P := by
  have : CharZero V := charZero_of_injective_algebraMap (algebraMap K V).injective
  have : IsGalois V (C V) := IsGalois.mk
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y H =>
    have h (τ : Gal(C V/V)) : τ x=x ∧ τ y=y := Affine.Point.some.inj (hf τ)
    obtain ⟨u,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun τ ↦ (h τ).1
    obtain ⟨v,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun τ ↦ (h τ).2
    let j := IsScalarTower.toAlgHom K V (C V)
    exact ⟨.some u v ((E.baseChange_nonsingular j.injective u v).mp H),rfl⟩

omit [E.IsElliptic] in
/-- A local coboundary witness for a torsion-valued representative is a division
point of a rational point over the completion. -/
theorem local_kummer_point {n : ℕ} (d : locallyTrivialCocycles E)
    (hd : ∀ σ, n • d.val σ=0) (hl : locallyTrivial E d.val V) (j : C K →ₐ[K] C V) :
    ∃ (P : pts E (C V)) (R : pts E V), gmap (IsScalarTower.toAlgHom K V (C V)) R=n • P ∧
      ∀ (τ : Gal(C V/V)) (σ : Gal(C K/K)), (∀ x, τ (j x)=j (σ x)) →
        gmap j (d.val σ)=gmap (τ.restrictScalars K).toAlgHom P-P := by
  have : CharZero V := charZero_of_injective_algebraMap (algebraMap K V).injective
  obtain ⟨P,hP⟩ := hl j
  have compat (τ : Gal(C V/V)) : ∃ σ : Gal(C K/K), ∀ x, τ (j x)=j (σ x) := by
    let : Algebra (C K) (C V) := j.toRingHom.toAlgebra
    let : IsScalarTower K (C K) (C V) := IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
    exact ⟨(τ.restrictScalars K).restrictNormal (C K),fun x ↦ ((τ.restrictScalars K).restrictNormal_commutes (C K) x).symm⟩
  have hf (τ : Gal(C V/V)) : gmap (τ.restrictScalars K).toAlgHom (n • P)=n • P := by
    obtain ⟨σ,hσ⟩ := compat τ
    have hz : n • gmap j (d.val σ) = 0 :=
      (map_nsmul (gmap j) n (d.val σ)).symm.trans
        ((congrArg (gmap j) (hd σ)).trans (map_zero (gmap j)))
    have hh : n • gmap j (d.val σ) = n • (gmap (τ.restrictScalars K).toAlgHom P - P) :=
      congrArg (n • ·) (hP τ σ hσ)
    rw [hz, nsmul_sub, ← map_nsmul] at hh
    exact sub_eq_zero.mp hh.symm
  obtain ⟨R,hR⟩ := local_fixed_descends (n • P) hf
  exact ⟨P,R,hR,hP⟩

end
end BSDResearch

end
/- ===== end BSD/LocalKummerRestriction.lean ===== -/

/- ===== begin BSD/UnramifiedKummer.lean (local BSD library) ===== -/
section

/- # Unramifiedness of locally soluble torsion cocycles at good places -/
namespace BSDResearch
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical
noncomputable section

/-- Extension of a valuation subring to an arbitrary extension field. -/
theorem exists_valuation_extension {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (R : ValuationSubring K) : ∃ A : ValuationSubring L, A.comap f=R := by
  let g := f.comp R.subtype
  obtain ⟨A,hA,hg⟩ := IsLocalRing.exists_factor_valuationRing g
  let e := g.codRestrict A.toSubring hA
  refine ⟨A,SetLike.ext fun x ↦ ?_⟩
  change f x ∈ A ↔ x ∈ R
  refine ⟨fun hx ↦ ?_,fun hx ↦ hA ⟨x,hx⟩⟩
  by_contra hn
  have h₀ : x≠0 := fun h ↦ hn (h ▸ R.zero_mem)
  let z : R := ⟨x⁻¹,(R.mem_or_inv_mem x).resolve_left hn⟩
  have hu : IsUnit (e z) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨f x,hx⟩,Subtype.ext ?_⟩
    change f x⁻¹*f x=1
    rw [← map_mul,inv_mul_cancel₀ h₀,map_one]
  have hz := IsUnit.of_map e z hu
  obtain ⟨u,hu'⟩ := hz
  have he : ((↑u⁻¹ : R) : K)=x := by
    apply mul_left_cancel₀ (inv_ne_zero h₀)
    have hh := congrArg (fun t : R ↦ (t:K)) u.mul_inv
    change ((↑u : R):K)*((↑u⁻¹:R):K)=1 at hh
    rw [hu'] at hh
    exact hh.trans (inv_mul_cancel₀ h₀).symm
  exact hn (he ▸ (↑u⁻¹ : R).property)

variable {K : Type*} [Field K] [NumberField K] {E : Affine K} [E.IsElliptic]
variable (v : HeightOneSpectrum (𝓞 K))
private abbrev V := v.adicCompletion K
private abbrev R := v.adicCompletionIntegers K

theorem exists_adic_valuation_extension : ∃ A : ValuationSubring (C (V v)),
    (A.comap (algebraMap (V v) (C (V v)))).toSubring = (algebraMap (R v) (V v)).range := by
  obtain ⟨A,hA⟩ := exists_valuation_extension (algebraMap (V v) (C (V v))) Valued.v.valuationSubring
  refine ⟨A,?_⟩
  rw [hA]
  ext x
  exact ⟨fun hx ↦ ⟨⟨x,hx⟩,rfl⟩,fun ⟨y,hy⟩ ↦ hy ▸ y.property⟩

end
end BSDResearch

end
/- ===== end BSD/UnramifiedKummer.lean ===== -/

section
namespace BSDResearch.TwoDescent
open WeierstrassCurve IsDedekindDomain
open scoped Classical WithZero
noncomputable section

section ValBound
variable {Ω : Type*} [Field Ω] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (val : Valuation Ω Γ)
theorem exists_base_bound {V : Type*} [Field V] [Algebra V Ω] [Algebra.IsAlgebraic V Ω] (y : Ω) :
    ∃ t : V, t ≠ 0 ∧ val y ≤ val (algebraMap V Ω t) := by
  by_contra hcon
  push Not at hcon
  have h1 : 1 < val y := by simpa using hcon 1 one_ne_zero
  have h0 : (0 : Γ) < val y := (zero_lt_iff.mpr one_ne_zero).trans h1
  have hc : ∀ t : V, val (algebraMap V Ω t) < val y := fun t ↦ by
    by_cases ht : t = 0
    · rw [ht, map_zero, map_zero]
      exact h0
    · exact hcon t ht
  have hint : IsIntegral V y := Algebra.IsIntegral.isIntegral y
  set p := minpoly V y with hp
  have hm : p.Monic := minpoly.monic hint
  set n := p.natDegree with hn
  have hroot : Polynomial.aeval y (Polynomial.X ^ n +
      ∑ i ∈ Finset.range n, Polynomial.C (p.coeff i) * Polynomial.X ^ i) = 0 := by
    rw [hn, ← hm.as_sum]
    exact minpoly.aeval V y
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at hroot
  have hy : y ^ n = -∑ i ∈ Finset.range n, algebraMap V Ω (p.coeff i) * y ^ i :=
    eq_neg_of_add_eq_zero_left hroot
  have hlt : val (∑ i ∈ Finset.range n, algebraMap V Ω (p.coeff i) * y ^ i) < val y ^ n := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ h0.ne')
    intro i hi
    rw [map_mul, map_pow]
    calc val (algebraMap V Ω (p.coeff i)) * val y ^ i < val y * val y ^ i :=
          mul_lt_mul_of_pos_right (hc _) (pow_pos h0 i)
      _ = val y ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ val y ^ n := pow_le_pow_right₀ h1.le (Finset.mem_range.mp hi)
  rw [← Valuation.map_neg, ← hy, map_pow] at hlt
  exact lt_irrefl _ hlt


end ValBound

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (w : HeightOneSpectrum R)

/-- An element that is integral at `w` is a fraction whose denominator is a unit at `w`. -/
theorem exists_frac_of_valuation_le_one {z : K} (hz : w.valuation K z ≤ 1) :
    ∃ α β : R, β ∉ w.asIdeal ∧ z * algebraMap R K β = algebraMap R K α := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
  have hvb0 : w.intValuation b ≠ 0 := w.intValuation_ne_zero' ⟨b, hb⟩
  set m : ℕ := (-(WithZero.log (w.intValuation b))).toNat with hm
  have hlog : WithZero.log (w.intValuation b) ≤ 0 := by
    rw [← WithZero.log_one]
    exact (WithZero.log_le_log hvb0 one_ne_zero).mpr (w.intValuation_le_one b)
  have hvb : w.intValuation b = WithZero.exp (-(m : ℤ)) := by
    rw [hm, Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log hvb0]
  have hva : w.intValuation a ≤ WithZero.exp (-(m : ℤ)) := by
    rw [map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap,
      div_le_one₀ (zero_lt_iff.mpr hvb0)] at hz
    exact hz.trans_eq hvb
  obtain ⟨𝔟, h𝔟⟩ := (w.intValuation_le_pow_iff_dvd b m).mp hvb.le
  have hnot : ¬ 𝔟 ≤ w.asIdeal := by
    intro hle
    obtain ⟨𝔠, rfl⟩ := Ideal.dvd_iff_le.mpr hle
    have hdvd : w.asIdeal ^ (m + 1) ∣ Ideal.span {b} := ⟨𝔠, by rw [h𝔟, pow_succ, mul_assoc]⟩
    have := (w.intValuation_le_pow_iff_dvd b (m + 1)).mpr hdvd
    rw [hvb, WithZero.exp_le_exp] at this
    push_cast at this
    omega
  obtain ⟨x, hx𝔟, hxw⟩ := Set.not_subset.mp hnot
  have ha : a ∈ w.asIdeal ^ m :=
    Ideal.dvd_iff_le.mp ((w.intValuation_le_pow_iff_dvd a m).mp hva)
      (Ideal.mem_span_singleton_self a)
  have hmem : a * x ∈ Ideal.span {b} := by
    rw [h𝔟]
    exact Ideal.mul_mem_mul ha hx𝔟
  obtain ⟨δ, hδ⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨δ, x, hxw, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hbK, ← map_mul, ← map_mul, hδ, mul_comm]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)

/-- A valuation that is integral on `R` with centre `w` has the same integers as `w`. -/
theorem le_one_of_valuation_le_one (hint : ∀ r : R, u (algebraMap R K r) ≤ 1)
    (hlt : ∀ r : R, u (algebraMap R K r) < 1 ↔ r ∈ w.asIdeal) {z : K}
    (hz : w.valuation K z ≤ 1) : u z ≤ 1 ∧ (w.valuation K z < 1 → u z < 1) ∧
      (w.valuation K z = 1 → u z = 1) := by
  obtain ⟨α, β, hβ, hzβ⟩ := exists_frac_of_valuation_le_one w hz
  have huβ : u (algebraMap R K β) = 1 :=
    le_antisymm (hint β) (not_lt.mp (mt (hlt β).mp hβ))
  have hwβ : w.valuation K (algebraMap R K β) = 1 :=
    le_antisymm (w.valuation_le_one β) (not_lt.mp (mt (w.valuation_lt_one_iff_mem β).mp hβ))
  have huz : u z = u (algebraMap R K α) := by
    rw [← hzβ, map_mul, huβ, mul_one]
  have hwz : w.valuation K z = w.valuation K (algebraMap R K α) := by
    rw [← hzβ, map_mul, hwβ, mul_one]
  refine ⟨huz ▸ hint α, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [huz, hlt, ← w.valuation_lt_one_iff_mem (K := K), ← hwz]
    exact h
  · rw [huz]
    refine le_antisymm (hint α) (not_lt.mp fun hh ↦ ?_)
    have := (w.valuation_lt_one_iff_mem (K := K) α).mpr ((hlt α).mp hh)
    rw [← hwz, h] at this
    exact lt_irrefl _ this

/-- **Parity transfer.** If `u a = (u b)²` for a valuation `u` centred at `w`, then the
normalized `w`-adic valuation of `a` is even. -/
theorem two_dvd_valuation_of_sq (hint : ∀ r : R, u (algebraMap R K r) ≤ 1)
    (hlt : ∀ r : R, u (algebraMap R K r) < 1 ↔ r ∈ w.asIdeal) (a b : Kˣ)
    (h : u a = u b ^ 2) : (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero a) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hπlt : w.valuation K π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  set γ := u π with hγ
  have hγ1 : γ < 1 := (le_one_of_valuation_le_one w u hint hlt hπlt.le).2.1 hπlt
  have hγ0 : γ ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ0
  have key : ∀ z : Kˣ, u z = γ ^ (-(Multiplicative.toAdd (w.valuationOfNeZero z))) := by
    intro z
    set n := Multiplicative.toAdd (w.valuationOfNeZero z) with hn
    have hwz : w.valuation K (z : K) = WithZero.exp n := (w.valuationOfNeZero_eq z).symm
    have hone : w.valuation K ((z : K) * π ^ n) = 1 := by
      rw [map_mul, map_zpow₀, hwz, hπ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    have := (le_one_of_valuation_le_one w u hint hlt hone.le).2.2 hone
    rw [map_mul, map_zpow₀] at this
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left this
  rw [key a, key b, ← zpow_natCast, ← zpow_mul] at h
  have hinj := zpow_right_injective₀ (zero_lt_iff.mpr hγ0) hγ1.ne h
  exact ⟨Multiplicative.toAdd (w.valuationOfNeZero b), by push_cast at hinj; omega⟩


/-- General `p`-divisibility transfer: if `u a = (u b) ^ p` for a valuation `u` centred at `w`,
then `p` divides the normalized `w`-adic valuation of `a`. -/
theorem dvd_valuation_of_pow {p : ℕ} (hint : ∀ r : R, u (algebraMap R K r) ≤ 1)
    (hlt : ∀ r : R, u (algebraMap R K r) < 1 ↔ r ∈ w.asIdeal) (a b : Kˣ)
    (h : u a = u b ^ p) : (p : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero a) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hπlt : w.valuation K π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  set γ := u π with hγ
  have hγ1 : γ < 1 := (le_one_of_valuation_le_one w u hint hlt hπlt.le).2.1 hπlt
  have hγ0 : γ ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ0
  have key : ∀ z : Kˣ, u z = γ ^ (-(Multiplicative.toAdd (w.valuationOfNeZero z))) := by
    intro z
    set n := Multiplicative.toAdd (w.valuationOfNeZero z) with hn
    have hwz : w.valuation K (z : K) = WithZero.exp n := (w.valuationOfNeZero_eq z).symm
    have hone : w.valuation K ((z : K) * π ^ n) = 1 := by
      rw [map_mul, map_zpow₀, hwz, hπ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    have := (le_one_of_valuation_le_one w u hint hlt hone.le).2.2 hone
    rw [map_mul, map_zpow₀] at this
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left this
  rw [key a, key b, ← zpow_natCast, ← zpow_mul] at h
  have hinj := zpow_right_injective₀ (zero_lt_iff.mpr hγ0) hγ1.ne h
  exact ⟨Multiplicative.toAdd (w.valuationOfNeZero b), by linarith⟩

end Dedekind
end
end BSDResearch.TwoDescent
end

section
namespace BSDResearch
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open TwoDescent
open scoped Classical Pointwise
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
private abbrev G (K : Type*) [Field K] := Gal(C K/K)
local instance : IsGalois K (C K) := IsGalois.mk

section Local

private abbrev Rv (v : HeightOneSpectrum (𝓞 K)) := v.adicCompletionIntegers K

variable (v : HeightOneSpectrum (𝓞 K)) (A : ValuationSubring (C (V v)))
  (hA : (A.comap (algebraMap (V v) (C (V v)))).toSubring = (algebraMap (Rv v) (V v)).range)

include hA

theorem valA_le_one_iff (y : V v) :
    A.valuation (algebraMap (V v) (C (V v)) y) ≤ 1 ↔ Valued.v y ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff]
  have h : y ∈ (A.comap (algebraMap (V v) (C (V v)))).toSubring ↔
      y ∈ (algebraMap (Rv v) (V v)).range := by rw [hA]
  constructor
  · intro hy
    obtain ⟨r, rfl⟩ := h.mp hy
    exact r.property
  · intro hy
    exact h.mpr ⟨⟨y, hy⟩, rfl⟩

theorem valA_lt_one_iff (y : V v) :
    A.valuation (algebraMap (V v) (C (V v)) y) < 1 ↔ Valued.v y < 1 := by
  by_cases hy : y = 0
  · subst hy
    simp
  · have h := valA_le_one_iff v A hA y⁻¹
    have hy' : algebraMap (V v) (C (V v)) y ≠ 0 := (map_ne_zero _).mpr hy
    have h1 : A.valuation (algebraMap (V v) (C (V v)) y⁻¹) ≤ 1 ↔
        1 ≤ A.valuation (algebraMap (V v) (C (V v)) y) := by
      rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy'))]
    have h2 : Valued.v y⁻¹ ≤ 1 ↔ 1 ≤ Valued.v y := by
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy))]
    rw [← not_le, ← not_le, ← h1, ← h2, h]

omit hA in
theorem valued_algebraMap (x : K) : Valued.v (algebraMap K (V v) x) = v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' x

theorem valA_global_lt_one_iff (x : K) :
    A.valuation (algebraMap K (C (V v)) x) < 1 ↔ v.valuation K x < 1 := by
  rw [IsScalarTower.algebraMap_apply K (V v) (C (V v)), valA_lt_one_iff v A hA,
    valued_algebraMap]

omit hA in
theorem exists_approx (x : V v) : ∃ z : K, Valued.v (x - algebraMap K (V v) z) ≤ 1 := by
  have hball : {y | Valued.v (y - x) < 1} ∈ nhds x := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (HeightOneSpectrum.denseRange_algebraMap K v x) _ hball
  have hw : Valued.v (algebraMap K (V v) z - x) < 1 := hwball
  exact ⟨z, by rw [Valuation.map_sub_swap]; exact hw.le⟩

/-- **Density.** A nonzero element of the compositum `Kᵥ · j(F)` has the valuation of an
element of `j(F)`. -/
theorem exists_global_same_valuation (j : C K →ₐ[K] C (V v)) (F : IntermediateField K (C K))
    {c : C (V v)}
    (hc : c ∈ IntermediateField.adjoin (V v) (Set.range fun z : F ↦ j (z : C K))) (hc0 : c ≠ 0) :
    ∃ b : F, b ≠ 0 ∧ A.valuation c = A.valuation (j (b : C K)) := by
  set S : Set (C (V v)) := Set.range fun z : F ↦ j (z : C K) with hS
  have hSmul : S * S ⊆ S := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a * b, by simp⟩
  have hone : (1 : C (V v)) ∈ S := ⟨1, by simp⟩
  have halg : (IntermediateField.adjoin (V v) S).toSubalgebra = Algebra.adjoin (V v) S :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ ↦
      Algebra.IsAlgebraic.isAlgebraic x
  have hc' : c ∈ Algebra.adjoin (V v) S := by
    rw [← halg]
    exact hc
  have hspan : c ∈ Submodule.span (V v) S := by
    refine Algebra.adjoin_induction (p := fun x _ ↦ x ∈ Submodule.span (V v) S)
      (fun x hx ↦ Submodule.subset_span hx) (fun r ↦ ?_) (fun x y _ _ hx hy ↦ add_mem hx hy)
      (fun x y _ _ hx hy ↦ ?_) hc'
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hone)
    · have hxy := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at hxy
      exact Submodule.span_mono hSmul hxy
  obtain ⟨n, f, g, hsum⟩ := Submodule.mem_span_set'.mp hspan
  have hg : ∀ i, ∃ z : F, j (z : C K) = (g i : C (V v)) := fun i ↦ (g i).property
  choose z hz using hg
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  set ϖV : V v := algebraMap K (V v) π with hϖV
  have hϖVv : Valued.v ϖV = WithZero.exp (-1 : ℤ) := (valued_algebraMap v π).trans hπ
  have hϖV0 : ϖV ≠ 0 := (map_ne_zero _).mpr hπ0
  set ϖ : C (V v) := algebraMap (V v) (C (V v)) ϖV with hϖ
  have hϖ0 : ϖ ≠ 0 := (map_ne_zero _).mpr hϖV0
  have hϖ1 : A.valuation ϖ < 1 := by
    rw [hϖ, valA_lt_one_iff v A hA, hϖVv, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have arch : ∀ y : C (V v), ∃ N : ℕ, A.valuation (ϖ ^ N * y) < 1 := by
    intro y
    obtain ⟨t, ht0, hty⟩ := exists_base_bound A.valuation (V := V v) y
    have hvt : Valued.v t ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
    set N := (WithZero.log (Valued.v t) + 1).toNat with hN
    refine ⟨N, ?_⟩
    have hNt : A.valuation (ϖ ^ N * algebraMap (V v) (C (V v)) t) < 1 := by
      rw [hϖ, ← map_pow, ← map_mul, valA_lt_one_iff v A hA, map_mul, map_pow, hϖVv,
        ← WithZero.exp_log hvt, ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero,
        WithZero.exp_lt_exp]
      have := Int.self_le_toNat (WithZero.log (Valued.v t) + 1)
      simp only [nsmul_eq_mul, mul_neg, mul_one]
      omega
    rw [map_mul] at hNt ⊢
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hty) hNt
  choose N hN using fun i ↦ arch (j (z i : C K) / c)
  set M := ∑ i, N i with hM
  have hMi : ∀ i, A.valuation (ϖ ^ M * (j (z i : C K) / c)) < 1 := by
    intro i
    have hle : N i ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hsplit : ϖ ^ M * (j (z i : C K) / c) =
        ϖ ^ (M - N i) * (ϖ ^ N i * (j (z i : C K) / c)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit, map_mul]
    have h1 : A.valuation (ϖ ^ (M - N i)) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one' hϖ1.le _
    exact lt_of_le_of_lt ((mul_le_mul' h1 le_rfl).trans_eq (one_mul _)) (hN i)
  choose k hk using fun i ↦ exists_approx v (f i / ϖV ^ M)
  set b : F := ∑ i, (π ^ M * k i) • z i with hb
  have hjb : j (b : C K) = ∑ i, algebraMap K (C (V v)) (π ^ M * k i) * j (z i : C K) := by
    have hcoe : (b : C K) = ∑ i, (π ^ M * k i) • (z i : C K) := by
      rw [hb]
      push_cast
      rfl
    rw [hcoe, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Algebra.smul_def]
  have hdiff : (c - j (b : C K)) / c =
      ∑ i, algebraMap (V v) (C (V v)) (f i / ϖV ^ M - algebraMap K (V v) (k i)) *
        (ϖ ^ M * (j (z i : C K) / c)) := by
    rw [hjb, ← hsum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hz i, Algebra.smul_def, IsScalarTower.algebraMap_apply K (V v) (C (V v)), hϖ]
    simp only [map_sub, map_mul, map_pow, map_div₀]
    rw [← hϖV]
    have hne : (algebraMap (V v) (C (V v))) ϖV ≠ 0 := hϖ0
    field_simp
  have hsmall : A.valuation ((c - j (b : C K)) / c) < 1 := by
    rw [hdiff]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i _
    rw [map_mul]
    exact lt_of_le_of_lt ((mul_le_mul' ((valA_le_one_iff v A hA _).mpr (hk i)) le_rfl).trans_eq
      (one_mul _)) (hMi i)
  have hquot : A.valuation (j (b : C K) / c) = 1 := by
    have h1 := Valuation.map_one_sub_of_lt _ hsmall
    rwa [show 1 - (c - j (b : C K)) / c = j (b : C K) / c by field_simp; ring] at h1
  have hc0' : A.valuation c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hval : A.valuation c = A.valuation (j (b : C K)) := by
    rw [map_div₀, div_eq_one_iff_eq hc0'] at hquot
    exact hquot.symm
  refine ⟨b, fun h0 ↦ hc0' ?_, hval⟩
  rw [hval, h0]
  simp

end Local

/-- Every prime of a finite Galois extension `F` of `K` inside `K̄` is the centre on `F` of a
valuation ring of `K̄ᵥ` lying over the completed integers, for some prime `v` of `K` and some
embedding of `K̄` into `K̄ᵥ`. -/
theorem exists_centred_valuation (F : IntermediateField K (C K)) [FiniteDimensional K F]
    [IsGalois K F] (w : HeightOneSpectrum (𝓞 F)) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (j : C K →ₐ[K] C (V v)) (A : ValuationSubring (C (V v))),
      (A.comap (algebraMap (V v) (C (V v)))).toSubring = (algebraMap (Rv v) (V v)).range ∧
      (∀ r : 𝓞 F, A.valuation (j (algebraMap F (C K) (algebraMap (𝓞 F) F r))) ≤ 1) ∧
      ∀ r : 𝓞 F, A.valuation (j (algebraMap F (C K) (algebraMap (𝓞 F) F r))) < 1 ↔
        r ∈ w.asIdeal := by
  let p : Ideal (𝓞 K) := w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 F))
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hp0 : p ≠ ⊥ := fun h ↦ w.ne_bot (Ideal.eq_bot_of_comap_eq_bot h)
  let v : HeightOneSpectrum (𝓞 K) := ⟨p, hp, hp0⟩
  obtain ⟨A, hA⟩ := exists_adic_valuation_extension v
  let j₀ : C K →ₐ[K] C (V v) := IsAlgClosed.lift
  have hmemA : ∀ (f : C K →ₐ[K] C (V v)) (r : 𝓞 F),
      f (algebraMap F (C K) (algebraMap (𝓞 F) F r)) ∈ A := by
    intro f r
    have h1 : IsIntegral ℤ (algebraMap (𝓞 F) F r) := RingOfIntegers.isIntegral_coe r
    have h3 : IsIntegral A (f (algebraMap F (C K) (algebraMap (𝓞 F) F r))) :=
      h1.map_of_comp_eq (Int.castRingHom A) ((f : C K →+* C (V v)).comp (algebraMap F (C K)))
        (RingHom.ext_int _ _)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
    rw [← hy]
    exact y.property
  let ι : 𝓞 F →+* C (V v) :=
    (j₀ : C K →+* C (V v)).comp ((algebraMap F (C K)).comp (algebraMap (𝓞 F) F))
  have hι : ∀ r, A.valuation (ι r) ≤ 1 := fun r ↦
    (ValuationSubring.valuation_le_one_iff A _).mpr (hmemA j₀ r)
  let 𝔮 : Ideal (𝓞 F) :=
    { carrier := {r | A.valuation (ι r) < 1}
      add_mem' := fun {a b} ha hb ↦ by
        change A.valuation (ι (a + b)) < 1
        rw [map_add]
        exact Valuation.map_add_lt _ ha hb
      zero_mem' := by
        change A.valuation (ι 0) < 1
        rw [map_zero, map_zero]
        exact zero_lt_iff.mpr one_ne_zero
      smul_mem' := fun c x hx ↦ by
        change A.valuation (ι (c * x)) < 1
        rw [map_mul, map_mul]
        exact lt_of_le_of_lt ((mul_le_mul' (hι c) le_rfl).trans_eq (one_mul _)) hx }
  have h𝔮mem : ∀ r, r ∈ 𝔮 ↔ A.valuation (ι r) < 1 := fun r ↦ Iff.rfl
  have h𝔮prime : 𝔮.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).mpr fun h ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · rw [h𝔮mem, map_one, map_one] at h
      exact lt_irrefl _ h
    · by_contra hcon
      push Not at hcon
      have hx1 : A.valuation (ι x) = 1 :=
        le_antisymm (hι x) (not_lt.mp ((h𝔮mem x).not.mp hcon.1))
      have hy1 : A.valuation (ι y) = 1 :=
        le_antisymm (hι y) (not_lt.mp ((h𝔮mem y).not.mp hcon.2))
      rw [h𝔮mem, map_mul, map_mul, hx1, hy1, one_mul] at hxy
      exact lt_irrefl _ hxy
  have h𝔮over : 𝔮.comap (algebraMap (𝓞 K) (𝓞 F)) = p := by
    ext x
    rw [Ideal.mem_comap, h𝔮mem]
    have hx : ι (algebraMap (𝓞 K) (𝓞 F) x) = algebraMap K (C (V v)) (algebraMap (𝓞 K) K x) := by
      change j₀ (algebraMap F (C K) (algebraMap (𝓞 F) F (algebraMap (𝓞 K) (𝓞 F) x))) = _
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F,
        IsScalarTower.algebraMap_apply (𝓞 K) K F, ← IsScalarTower.algebraMap_apply K F (C K),
        j₀.commutes]
    rw [hx, valA_global_lt_one_iff v A hA]
    exact v.valuation_lt_one_iff_mem x
  have h𝔮P : 𝔮 ∈ p.primesOver (𝓞 F) := ⟨h𝔮prime, ⟨h𝔮over.symm⟩⟩
  have hwP : w.asIdeal ∈ p.primesOver (𝓞 F) := ⟨w.isPrime, ⟨rfl⟩⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 K) K F (𝓞 F) h𝔮P hwP
  let g : G K := σ.liftNormal (C K)
  let j : C K →ₐ[K] C (V v) := j₀.comp (g : C K →ₐ[K] C K)
  have hj : ∀ r : 𝓞 F, j (algebraMap F (C K) (algebraMap (𝓞 F) F r)) =
      ι (galRestrict (𝓞 K) K F (𝓞 F) σ r) := by
    intro r
    change j₀ (g (algebraMap F (C K) (algebraMap (𝓞 F) F r))) =
      j₀ (algebraMap F (C K) (algebraMap (𝓞 F) F (galRestrict (𝓞 K) K F (𝓞 F) σ r)))
    rw [algebraMap_galRestrict_apply]
    exact congrArg j₀ (σ.liftNormal_commutes (C K) _)
  refine ⟨v, j, A, hA, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [hj]
    exact hι _
  · rw [hj, ← h𝔮mem, ← hσ, Ideal.mem_comap]


end
end BSDResearch
end
/- ===== begin DegreeOne.lean (local BSD library) ===== -/
section

/-
# Degree-one continuous cohomology in terms of inhomogeneous cocycles

Mathlib's `continuousCohomology 1 X` is the homology of the complex of homogeneous cochains
in `TopModuleCat`. This file unwinds it: every class is represented by a cycle `z`, and
`inhom X z : G → X`, `σ ↦ F(1)(σ)` is a continuous crossed homomorphism; the class of `z`
vanishes exactly when `inhom X z` is a principal crossed homomorphism `σ ↦ σ a - a`.
Restriction along a continuous group homomorphism is precomposition.
-/

open CategoryTheory Limits

namespace BSDResearch.ShaBridge

universe u v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private noncomputable def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

section Rep

open TopRep ContRepresentation ContinuousCohomology

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

/-- The inhomogeneous cocycle `σ ↦ F(1)(σ)` attached to a degree-one cycle. -/
private noncomputable def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

theorem continuous_inhom (z : cocycles X 1) : Continuous (inhom X z) :=
  (((homogeneousCochains X).iCycles 1 z).1 1).continuous

theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact (sub_eq_zero.mp h2.symm)

/-- `inhom z` is a crossed homomorphism. -/
theorem inhom_mul (z : cocycles X 1) (σ τ : G) :
    inhom X z (σ * τ) = inhom X z σ + X.ρ σ (inhom X z τ) := by
  have h1 := cochain_eq z σ (σ * τ)
  have h2 := inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  show _ = _ + X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ)
  rw [h2]
  abel

theorem inhom_sub (z z' : cocycles X 1) (σ : G) :
    inhom X (z - z') σ = inhom X z σ - inhom X z' σ := by
  show ((homogeneousCochains X).iCycles 1 (z - z')).1 1 σ = _
  rw [map_sub]
  rfl

theorem inhom_zero (σ : G) : inhom X (0 : cocycles X 1) σ = 0 := by
  show ((homogeneousCochains X).iCycles 1 0).1 1 σ = _
  rw [map_zero]
  rfl

theorem inhom_nsmul (n : ℕ) (z : cocycles X 1) (σ : G) :
    inhom X (n • z) σ = n • inhom X z σ := by
  show ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ = _
  rw [map_nsmul]
  rfl

/-- A cycle whose class vanishes has a principal inhomogeneous cocycle. -/
theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact iCycles_toCycles _ 0 b
  have h2 := inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [h1, h2]
  exact d₀_apply X b 1 σ

/-- A cycle with principal inhomogeneous cocycle has vanishing class. The degree-zero cochain
`σ ↦ σ a` is continuous because it equals `inhom z + a`. -/
theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X) (h : ∀ σ, inhom X z σ = X.ρ σ a - a) :
    π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show inhom X z σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [cochain_eq z x y, h, h]
    refine (d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact homologyπ_toCycles _ 0 b

theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

variable (φ : H →ₜ* G)

theorem map_π (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) =
      π (res (φ : H →* G) X) 1 (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) :=
  ConcreteCategory.congr_hom (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z

/-- Restriction is precomposition on inhomogeneous cocycles. -/
theorem inhom_cocyclesMap (z : cocycles X 1) (τ : H) :
    inhom (res (φ : H →* G) X) (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) τ =
      inhom X z (φ τ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1) z
  show ((homogeneousCochains (res (φ : H →* G) X)).iCycles 1
    (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z)).1 1 τ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show ((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ) = _
  rw [map_one]
  rfl

/-- If the restriction of the class of `z` along `φ` vanishes, then `inhom z ∘ φ` is principal. -/
theorem inhom_of_map_eq_zero (z : cocycles X 1)
    (h : ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0) :
    ∃ a : X, ∀ τ : H, inhom X z (φ τ) = X.ρ (φ τ) a - a := by
  rw [map_π] at h
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h
  exact ⟨a, fun τ ↦ (inhom_cocyclesMap φ z τ).symm.trans (ha τ)⟩

end Rep

end BSDResearch.ShaBridge

end
/- ===== end DegreeOne.lean ===== -/

/- ===== begin ShaBridge.lean (local BSD library) ===== -/
section

/-
# Injection of the registry Tate–Shafarevich group into the explicit cocycle quotient

`WeierstrassCurve.Affine.tateShafarevich` (registry, continuous cohomology) is mapped
injectively into `OMA.S_wp_birch_and_swinnerton_dyer_conjecture.sha` (explicit cocycles modulo
global coboundaries), compatibly with multiplication by natural numbers.
-/

open CategoryTheory WeierstrassCurve NumberField IsDedekindDomain ContinuousCohomology
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

namespace BSDResearch.ShaBridge

noncomputable section

/- ### Two embeddings of a normal algebraic extension differ by an automorphism -/

theorem exists_algEquiv_of_ringHom {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
    [Normal K L] (f g : L →+* M) (hfg : ∀ r : K, g (algebraMap K L r) = f (algebraMap K L r)) :
    ∃ ρ : L ≃ₐ[K] L, ∀ x, g x = f (ρ x) := by
  let _ : Algebra K M := (f.comp (algebraMap K L)).toAlgebra
  let f' : L →ₐ[K] M := { f with commutes' := fun _ ↦ rfl }
  let g' : L →ₐ[K] M := { g with commutes' := fun r ↦ hfg r }
  let e : L ≃ₐ[K] f'.fieldRange := AlgEquiv.ofInjectiveField f'
  have : Normal K f'.fieldRange := Normal.of_algEquiv e
  have hr : (g'.comp e.symm.toAlgHom).fieldRange = f'.fieldRange :=
    AlgHom.fieldRange_of_normal (E := f'.fieldRange) _
  have hmem (x : L) : g' x ∈ f'.range := by
    have h1 : g' x ∈ (g'.comp e.symm.toAlgHom).fieldRange := ⟨e x, by simp⟩
    rw [hr] at h1
    exact h1
  let ρ' : L →ₐ[K] L := e.symm.toAlgHom.comp
    ((g'.codRestrict f'.range hmem).comp (AlgHom.id K L))
  have hρ' (x : L) : f (ρ' x) = g x := by
    have h1 : e (ρ' x) = ⟨g' x, hmem x⟩ := e.apply_symm_apply ⟨g' x, hmem x⟩
    exact congrArg Subtype.val h1
  exact ⟨AlgEquiv.ofBijective ρ' (Algebra.IsAlgebraic.algHom_bijective ρ'), fun x ↦ (hρ' x).symm⟩

/- ### Conjugating a principal crossed homomorphism -/

theorem crossed_conj {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m)) (hone : ∀ m, act 1 m = m)
    (c : G → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (t r s : G) (hrs : t * r = r * s) (Q : M) (hQ : c t = act t Q - Q) :
    c s = act s (act r⁻¹ (Q + c r)) - act r⁻¹ (Q + c r) := by
  have hs : s = r⁻¹ * (t * r) := by rw [hrs, inv_mul_cancel_left]
  have h1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one, hone] at this
    exact left_eq_add.mp this
  have hinv : c r⁻¹ = -act r⁻¹ (c r) := by
    have := hc r⁻¹ r
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h2 : act s (act r⁻¹ (Q + c r)) = act r⁻¹ (act t (Q + c r)) := by
    rw [← hmul, ← hmul, hs, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rw [h2, hs, hc, hc, hinv, hQ]
  simp only [map_add, map_sub]
  abel

/- ### The restriction map of absolute Galois groups -/

universe u

/-- `Field.absoluteGaloisGroup.map f` is restriction along some embedding of algebraic closures
extending `f`. -/
theorem absoluteGaloisGroup_map_spec {K V : Type u} [Field K] [Field V] (f : K →+* V) :
    ∃ g₀ : AlgebraicClosure K →+* AlgebraicClosure V,
      (∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
        algebraMap V (AlgebraicClosure V) (f r)) ∧
      ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        g₀ ((Field.absoluteGaloisGroup.map f τ).toAlgHom x) = τ.toAlgHom (g₀ x) := by
  let _ : Algebra K V := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := g.toAlgebra
  refine ⟨g, fun r ↦ g.commutes r, fun τ x ↦ ?_⟩
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (AlgebraicClosure K) x

variable {K : Type u} [Field K] (E : Affine K)

/-- Degree-one cycles of the registry Galois representation, with universes pinned to those of
`WeierstrassCurve.Affine.tateShafarevich`. -/
private abbrev Z1 : Type u := ContinuousCohomology.cocycles.{0, u, u} (Affine.galoisRepresentation E) 1

/-- The projection from cycles to `H¹`. -/
private abbrev cls (z : Z1 E) : continuousCohomology.{0, u, u} 1 (Affine.galoisRepresentation E) :=
  ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1 z

/-- The explicit cocycle of a cycle. -/
private abbrev coc (z : Z1 E) : Field.absoluteGaloisGroup K → Affine.Point (E⁄(AlgebraicClosure K)) :=
  inhom.{0, u, u} (Affine.galoisRepresentation E) z

theorem cls_sub (z z' : Z1 E) : cls E (z - z') = cls E z - cls E z' :=
  map_sub (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1)) z z'

theorem cls_zero : cls E 0 = 0 :=
  map_zero (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1))

theorem cls_nsmul (n : ℕ) (z : Z1 E) : cls E (n • z) = n • cls E z :=
  map_nsmul (ConcreteCategory.hom
    (ContinuousCohomology.π.{0, u, u} (Affine.galoisRepresentation E) 1)) n z

/-- **Easy direction of the local condition.** If the class of `z` restricts to zero in
`H¹(G_V, E(K̄))`, then `inhom z` is locally trivial at `V` in the sense of the explicit
statement: a witness among global algebraic points is pushed into the local geometric points,
for *every* embedding `j` of algebraic closures. -/
theorem locallyTrivial_of_restriction (z : Z1 E) (V : Type u) [Field V] [Algebra K V]
    (h : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (cls E z) = 0) :
    locallyTrivial E (coc E z) V := by
  intro j
  obtain ⟨(Q : Affine.Point (E⁄(AlgebraicClosure K))), hQ⟩ := inhom_of_map_eq_zero (Field.absoluteGaloisGroup.map (algebraMap K V)) z h
  obtain ⟨g₀, hg₀K, hg₀⟩ := absoluteGaloisGroup_map_spec (algebraMap K V)
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_of_ringHom (K := K) g₀ j.toRingHom (fun r ↦ by
    rw [hg₀K]
    exact (j.commutes r).trans
      (IsScalarTower.algebraMap_apply K V (AlgebraicClosure V) r))
  let ρ' : Field.absoluteGaloisGroup K := ρ
  refine ⟨Affine.Point.map (W' := E) j
    (Affine.Point.map (W' := E) (ρ'⁻¹).toAlgHom (Q + coc E z ρ')), fun τ σ hτσ ↦ ?_⟩
  have hrs : Field.absoluteGaloisGroup.map (algebraMap K V) τ * ρ' = ρ' * σ := by
    apply AlgEquiv.ext
    intro x
    apply g₀.injective
    show g₀ ((Field.absoluteGaloisGroup.map (algebraMap K V) τ).toAlgHom (ρ x)) = g₀ (ρ (σ.toAlgHom x))
    rw [hg₀, ← hρ, ← hρ]
    exact hτσ x
  have key := crossed_conj (fun a : Field.absoluteGaloisGroup K ↦
      Affine.Point.map (W' := E) a.toAlgHom)
    (fun a b m ↦ (Affine.Point.map_map (W' := E) b.toAlgHom a.toAlgHom m).symm)
    (fun m ↦ Affine.Point.map_id' m)
    (coc E z) (fun a b ↦ inhom_mul z a b)
    (Field.absoluteGaloisGroup.map (algebraMap K V) τ) ρ' σ hrs Q (hQ τ)
  have hcomp : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j :=
    AlgHom.ext fun x ↦ (hτσ x).symm
  have e1 (R : Affine.Point (E⁄(AlgebraicClosure K))) :
      Affine.Point.map (W' := E) j (Affine.Point.map (W' := E) σ.toAlgHom R) =
        Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom
          (Affine.Point.map (W' := E) j R) := by
    rw [Affine.Point.map_map, Affine.Point.map_map, hcomp]
  rw [key, map_sub, e1]

theorem sub_coboundary (z z' : Z1 E) (h : cls E z = cls E z') :
    ∃ P : Affine.Point (E⁄(AlgebraicClosure K)), ∀ σ : Field.absoluteGaloisGroup K,
      coc E z σ - coc E z' σ = Affine.Point.map (W' := E) σ.toAlgHom P - P := by
  have h0 : cls E (z - z') = 0 := by rw [cls_sub, h, sub_self]
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h0
  exact ⟨a, fun σ ↦ (inhom_sub z z' σ).symm.trans (ha σ)⟩

theorem π_surjective (x : continuousCohomology.{0, u, u} 1 (Affine.galoisRepresentation E)) :
    ∃ z : Z1 E, cls E z = x :=
  π_one_surjective.{0, u, u} (Affine.galoisRepresentation E) x

variable [NumberField K]

/-- The explicit locally trivial cocycle of a cycle whose class is in the registry group. -/
private def toCocycle (z : Z1 E) (hz : cls E z ∈ E.tateShafarevich) :
    locallyTrivialCocycles E := by
  refine ⟨coc E z, fun P ↦ ?_, fun σ τ ↦ inhom_mul z σ τ, fun v ↦ ?_, fun v ↦ ?_⟩
  · have : DiscreteTopology (Affine.galoisRepresentation E).V :=
      ⟨(Affine.galoisRepresentation E).hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
    exact (continuous_inhom z).isOpen_preimage {P} (isOpen_discrete _)
  · exact locallyTrivial_of_restriction E z _ ((mem_tateShafarevich _ _ _ _).mp hz.1 v)
  · exact locallyTrivial_of_restriction E z _ ((mem_tateShafarevich _ _ _ _).mp hz.2 v)

/-- **The comparison map** from the registry Tate–Shafarevich group to the explicit quotient. -/
private def shaMap (x : E.tateShafarevich) : sha E :=
  Quot.mk _ (toCocycle E (π_surjective E x.1).choose
    ((π_surjective E x.1).choose_spec.symm ▸ x.2))

theorem shaMap_mk (z : Z1 E) (hz : cls E z ∈ E.tateShafarevich) :
    shaMap E ⟨cls E z, hz⟩ = Quot.mk _ (toCocycle E z hz) :=
  Quot.sound (sub_coboundary E _ _ (π_surjective E (cls E z)).choose_spec)

/-- **Injectivity.** If two registry classes have explicit cocycles differing by a global
coboundary `σ P - P`, they are equal in continuous cohomology. -/
theorem shaMap_injective : Function.Injective (shaMap E) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  obtain ⟨z, rfl⟩ := π_surjective E x
  obtain ⟨z', rfl⟩ := π_surjective E y
  rw [shaMap_mk, shaMap_mk] at h
  obtain ⟨P, hP⟩ := (sha_eq_iff _ _).mp h
  apply Subtype.ext
  have h0 : cls E (z - z') = 0 :=
    π_eq_zero_of_inhom _ P (fun σ ↦ (inhom_sub z z' σ).trans (hP σ))
  rw [cls_sub] at h0
  exact sub_eq_zero.mp h0

theorem shaMap_zero : shaMap E 0 = shaZero E := by
  have h1 : (0 : E.tateShafarevich) =
      ⟨cls E 0, by rw [cls_zero]; exact zero_mem _⟩ := Subtype.ext (cls_zero E).symm
  rw [h1, shaMap_mk]
  exact congrArg (Quot.mk _) (Subtype.ext (funext fun σ ↦ inhom_zero σ))

theorem shaMap_nsmul (n : ℕ) (x : E.tateShafarevich) :
    shaMap E (n • x) = shaMultiple n (shaMap E x) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨z, rfl⟩ := π_surjective E x
  have h1 : n • (⟨cls E z, hx⟩ : E.tateShafarevich) =
      ⟨cls E (n • z), by rw [cls_nsmul]; exact nsmul_mem hx n⟩ :=
    Subtype.ext (cls_nsmul E n z).symm
  rw [h1, shaMap_mk, shaMap_mk]
  exact congrArg (Quot.mk _) (Subtype.ext (funext fun σ ↦ inhom_nsmul n z σ))

end

end BSDResearch.ShaBridge

end
/- ===== end ShaBridge.lean ===== -/

section
namespace BSDResearch
open WeierstrassCurve NumberField OMA.S_wp_birch_and_swinnerton_dyer_conjecture
namespace ShaBridge

universe u

variable {K : Type u} [Field K] [NumberField K] (E : Affine K)

/-- The comparison map sends registry classes killed by `n` to explicit classes killed by `n`. -/
theorem shaMultiple_shaMap_of_nsmul {n : ℕ} (x : E.tateShafarevich) (hx : n • x = 0) :
    shaMultiple n (shaMap E x) = shaZero E := by
  rw [← shaMap_nsmul, hx, shaMap_zero]

/-- The injection of `n`-torsion: registry `Ш(E)[n]` into the explicit cocycle quotient's `[n]`. -/
private noncomputable def torsionMap (n : ℕ) (x : {x : E.tateShafarevich // n • x = 0}) :
    {a : sha E // shaMultiple n a = shaZero E} :=
  ⟨shaMap E x.1, shaMultiple_shaMap_of_nsmul E x.1 x.2⟩

theorem torsionMap_injective (n : ℕ) : Function.Injective (torsionMap E n) :=
  fun _ _ h ↦ Subtype.ext (shaMap_injective E (congrArg Subtype.val h))

/-- **Finiteness transfer.** If the classes of the explicit locally trivial cocycle quotient
killed by `n` form a finite set, so do the classes of the registry Tate-Shafarevich group killed
by `n`. No hypothesis on `E` (not even that it is elliptic). -/
theorem finite_registry_torsion_of_explicit (n : ℕ)
    (h : Finite {a : sha E // shaMultiple n a = shaZero E}) :
    Finite {x : E.tateShafarevich // n • x = 0} :=
  Finite.of_injective (torsionMap E n) (torsionMap_injective E n)

end ShaBridge

end BSDResearch
end

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1

open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open BSDResearch BSDResearch.TwoDescent
open scoped Classical

noncomputable section PrimePDescent

variable {K : Type*} [Field K] [NumberField K]

private abbrev CK (K : Type*) [Field K] := AlgebraicClosure K
private abbrev GK (K : Type*) [Field K] := Gal(CK K/K)

local instance : IsGalois K (CK K) := IsGalois.mk

local instance intermediateNumberField (F : IntermediateField K (CK K)) [FiniteDimensional K F] :
    NumberField F :=
  NumberField.of_module_finite K F

/-- Local unramifiedness hypothesis parameterized over an arbitrary number field `K`. -/
private def LocalUnramP (E : Affine K) (p : ℕ) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 K))
    (A : ValuationSubring (AlgebraicClosure (v.adicCompletion K))),
    (A.comap (algebraMap (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)))).toSubring =
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)).range →
    A.valuation (algebraMap K (AlgebraicClosure (v.adicCompletion K)) E.a₁) ≤ 1 →
    A.valuation (algebraMap K (AlgebraicClosure (v.adicCompletion K)) E.a₂) ≤ 1 →
    A.valuation (algebraMap K (AlgebraicClosure (v.adicCompletion K)) E.a₃) ≤ 1 →
    A.valuation (algebraMap K (AlgebraicClosure (v.adicCompletion K)) E.a₄) ≤ 1 →
    A.valuation (algebraMap K (AlgebraicClosure (v.adicCompletion K)) E.a₆) ≤ 1 →
    A.valuation (algebraMap K (AlgebraicClosure (v.adicCompletion K)) E.Δ) = 1 →
    A.valuation (p : AlgebraicClosure (v.adicCompletion K)) = 1 →
  ∀ (F : IntermediateField (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))),
    FiniteDimensional (v.adicCompletion K) F →
  ∀ (Q : Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion K))))
    (s : AlgebraicClosure (v.adicCompletion K)),
    s ≠ 0 → s ^ p ∈ F →
    (∀ τ : Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)),
      τ ∈ F.fixingSubgroup →
      p • (Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom Q - Q) = 0) →
    (∀ τ : Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)),
      τ ∈ F.fixingSubgroup →
      Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom Q = Q → τ s = s) →
    ∃ c : F, c ≠ 0 ∧
      A.valuation (s ^ p) = A.valuation (c : AlgebraicClosure (v.adicCompletion K)) ^ p

/-- Existence of a primitive `p`-th root of unity in `K̄`. -/
private lemma exists_prim_root (p : ℕ) (hp : p.Prime) :
    ∃ ζ : CK K, ζ ^ p = 1 ∧ ζ ≠ 1 := by
  let Φ : Polynomial (CK K) := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hp2 : 2 ≤ p := hp.two_le
  have hdeg : Φ.natDegree = p - 1 := by
    have hlead : Φ.coeff (p - 1) = 1 := by
      simp [Φ, Polynomial.coeff_X_pow, Finset.mem_range.mpr (Nat.sub_lt hp.pos one_pos)]
    have hle : Φ.natDegree ≤ p - 1 := by
      refine Polynomial.natDegree_sum_le _ _ |>.trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
      dsimp only [Function.comp_apply]
      rw [Polynomial.natDegree_X_pow]
      exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero))
  have hΦ0 : Φ ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hdeg_ne : Φ.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hΦ0, hdeg]
    exact_mod_cast (show p - 1 ≠ 0 by omega)
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root Φ hdeg_ne
  have hprod : (ζ - 1) * Φ.eval ζ = ζ ^ p - 1 := by
    simp only [Φ, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_geom_sum ζ p
  have hpow : ζ ^ p = 1 := by
    have h0 : ζ ^ p - 1 = 0 := by
      rw [← hprod, Polynomial.IsRoot.def.mp hζ, mul_zero]
    exact sub_eq_zero.mp h0
  have hne1 : ζ ≠ 1 := by
    intro h1
    have hev : Φ.eval 1 = (p : CK K) := by
      simp [Φ, Polynomial.eval_finsetSum]
    have h0 : (p : CK K) = 0 := by rw [← hev, ← h1]; exact Polynomial.IsRoot.def.mp hζ
    exact hp.ne_zero (Nat.cast_eq_zero.mp h0)
  exact ⟨ζ, hpow, hne1⟩

/-- Coordinates of `E[p](K̄)` together with the `p`-th roots of unity in `K̄`. -/
private def torsionCoords (E : Affine K) (p : ℕ) : Set (CK K) :=
  {z : CK K | z ^ p = 1} ∪
  {x : CK K | ∃ (y : CK K) (h : Affine.Nonsingular (E⁄(CK K)) x y), p • Affine.Point.some x y h = 0} ∪
  {y : CK K | ∃ (x : CK K) (h : Affine.Nonsingular (E⁄(CK K)) x y), p • Affine.Point.some x y h = 0}

private def divFieldP (E : Affine K) (p : ℕ) : IntermediateField K (CK K) :=
  IntermediateField.adjoin K (torsionCoords E p)

private lemma torsionCoords_finite (E : Affine K) (p : ℕ) (hp : p.Prime)
    (hfin : Finite {P : Affine.Point (E⁄(CK K)) // p • P = 0}) :
    (torsionCoords E p).Finite := by
  have hroots : {z : CK K | z ^ p = 1}.Finite := by
    let f : Polynomial (CK K) := Polynomial.X ^ p - 1
    have hf : f ≠ 0 := by
      intro h
      have h1 := congrArg (fun q : Polynomial (CK K) ↦ q.coeff p) h
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
        Polynomial.coeff_one, hp.ne_zero, Polynomial.coeff_zero, sub_zero] at h1
      exact one_ne_zero h1
    refine (f.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf,
      Polynomial.IsRoot.def, f, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    exact sub_eq_zero.mpr hz
  let getX : {P : Affine.Point (E⁄(CK K)) // p • P = 0} → CK K := fun P ↦
    match P.1 with | .zero => 0 | .some x _ _ => x
  let getY : {P : Affine.Point (E⁄(CK K)) // p • P = 0} → CK K := fun P ↦
    match P.1 with | .zero => 0 | .some _ y _ => y
  have hx : {x : CK K | ∃ (y : CK K) (h : Affine.Nonsingular (E⁄(CK K)) x y),
      p • Affine.Point.some x y h = 0}.Finite :=
    (Set.finite_range getX).subset fun x ⟨y, h, hp0⟩ ↦ ⟨⟨.some x y h, hp0⟩, rfl⟩
  have hy : {y : CK K | ∃ (x : CK K) (h : Affine.Nonsingular (E⁄(CK K)) x y),
      p • Affine.Point.some x y h = 0}.Finite :=
    (Set.finite_range getY).subset fun y ⟨x, h, hp0⟩ ↦ ⟨⟨.some x y h, hp0⟩, rfl⟩
  exact (hroots.union hx).union hy

private lemma divFieldP_finiteDimensional (E : Affine K) (p : ℕ) (hp : p.Prime)
    (hfin : Finite {P : Affine.Point (E⁄(CK K)) // p • P = 0}) :
    FiniteDimensional K (divFieldP E p) := by
  have : Finite (torsionCoords E p) := (torsionCoords_finite E p hp hfin).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x

private lemma divFieldP_normal (E : Affine K) (p : ℕ) :
    Normal K (divFieldP E p) := by
  refine IntermediateField.normal_iff_forall_map_le.mpr fun σ ↦ ?_
  rw [divFieldP, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
  rintro _ ⟨z, hz, rfl⟩
  refine IntermediateField.subset_adjoin K _ ?_
  rcases hz with (hz | ⟨y, h, hp0⟩) | ⟨x, h, hp0⟩
  · left; left
    change (σ z) ^ p = 1
    rw [← map_pow, hz, map_one]
  · left; right
    have hm : Affine.Point.map (W' := E) σ (.some z y h) =
        .some (σ z) (σ y) ((E.baseChange_nonsingular σ.injective z y).mpr h) := rfl
    refine ⟨σ y, (E.baseChange_nonsingular σ.injective z y).mpr h, ?_⟩
    rw [← hm, ← map_nsmul, hp0, map_zero]
  · right
    have hm : Affine.Point.map (W' := E) σ (.some x z h) =
        .some (σ x) (σ z) ((E.baseChange_nonsingular σ.injective x z).mpr h) := rfl
    refine ⟨σ x, (E.baseChange_nonsingular σ.injective x z).mpr h, ?_⟩
    rw [← hm, ← map_nsmul, hp0, map_zero]

omit [NumberField K] in
private lemma torsion_fixed_p (E : Affine K) (p : ℕ) {σ : GK K}
    (hσ : σ ∈ (divFieldP E p).fixingSubgroup)
    (P : Affine.Point (E⁄(CK K))) (hP : p • P = 0) :
    Affine.Point.map (W' := E) σ.toAlgHom P = P := by
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  cases P with
  | zero => exact map_zero _
  | some x y h =>
    have hx : σ x = x := hσ x (IntermediateField.subset_adjoin K _ (Or.inl (Or.inr ⟨y, h, hP⟩)))
    have hy : σ y = y := hσ y (IntermediateField.subset_adjoin K _ (Or.inr ⟨x, h, hP⟩))
    simp only [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

/-- Additive subgroup `E[p](K̄)` as a `ZMod p`-vector space. -/
private def torsionSubgroup (E : Affine K) (p : ℕ) : AddSubgroup (Affine.Point (E⁄(CK K))) where
  carrier := {P | p • P = 0}
  add_mem' {P Q} hP hQ := by
    change p • (P + Q) = 0
    rw [nsmul_add, hP, hQ, add_zero]
  zero_mem' := nsmul_zero p
  neg_mem' {P} hP := by
    change p • (-P) = 0
    have h : p • (-P) + p • P = 0 := by rw [← nsmul_add, neg_add_cancel, nsmul_zero]
    rw [hP, add_zero] at h
    exact h

omit [NumberField K] in
private lemma zmod_smul_add {p : ℕ} (hp : p.Prime) {E : Affine K}
    (a b : ZMod p) (P : torsionSubgroup E p) :
    (a + b).val • P.1 = a.val • P.1 + b.val • P.1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [ZMod.val_add, ← add_nsmul]
  have hdiv : p * ((a.val + b.val) / p) + (a.val + b.val) % p = a.val + b.val :=
    Nat.div_add_mod _ p
  have h0 : (p * ((a.val + b.val) / p)) • P.1 = 0 := by
    rw [mul_comm, mul_nsmul', P.2, nsmul_zero]
  conv_rhs => rw [← hdiv, add_nsmul, h0, zero_add]

omit [NumberField K] in
private lemma zmod_smul_mul {p : ℕ} (hp : p.Prime) {E : Affine K}
    (a b : ZMod p) (P : torsionSubgroup E p) :
    (a * b).val • P.1 = a.val • (b.val • P.1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [ZMod.val_mul, ← mul_nsmul']
  have hdiv : p * ((a.val * b.val) / p) + (a.val * b.val) % p = a.val * b.val :=
    Nat.div_add_mod _ p
  have h0 : (p * ((a.val * b.val) / p)) • P.1 = 0 := by
    rw [mul_comm, mul_nsmul', P.2, nsmul_zero]
  conv_rhs => rw [← hdiv, add_nsmul, h0, zero_add]

private abbrev torsionModule (E : Affine K) (p : ℕ) (hp : p.Prime) :
    Module (ZMod p) (torsionSubgroup E p) :=
  have : NeZero p := ⟨hp.ne_zero⟩
  { smul := fun a P ↦ ⟨a.val • P.1, by
      change p • (a.val • P.1) = 0
      rw [← mul_nsmul', mul_comm, mul_nsmul', P.2, nsmul_zero]⟩
    one_smul := fun P ↦ by
      apply Subtype.ext
      change (1 : ZMod p).val • P.1 = P.1
      rw [ZMod.val_one'' hp.ne_one, one_nsmul]
    mul_smul := fun a b P ↦ Subtype.ext (zmod_smul_mul hp a b P)
    smul_zero := fun a ↦ Subtype.ext (nsmul_zero a.val)
    smul_add := fun a P Q ↦ Subtype.ext (nsmul_add P.1 Q.1 a.val)
    add_smul := fun a b P ↦ Subtype.ext (zmod_smul_add hp a b P)
    zero_smul := fun P ↦ by
      apply Subtype.ext
      change (0 : ZMod p).val • P.1 = 0
      rw [ZMod.val_zero, zero_nsmul] }

/-- Prime-`p` Kummer descent via Hilbert 90 / Lagrange resolvent over `F = K(E[p], ζ_p)`. -/
private lemma exists_descent_radical_p (E : Affine K) (p : ℕ) (hp : p.Prime)
    [FiniteDimensional K (divFieldP E p)]
    (d : locallyTrivialCocycles E) (hd : ∀ σ, p • d.val σ = 0)
    (σ : GK K) (hσ : σ ∈ (divFieldP E p).fixingSubgroup) (hne : d.val σ ≠ 0) :
    ∃ s : CK K, s ≠ 0 ∧ s ^ p ∈ divFieldP E p ∧ σ s ≠ s ∧
      ∀ τ ∈ (divFieldP E p).fixingSubgroup, d.val τ = 0 → τ s = s := by
  set F := divFieldP E p with hF
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (torsionSubgroup E p) := torsionModule E p hp
  have hom : ∀ τ₁ : GK K, τ₁ ∈ F.fixingSubgroup → ∀ τ₂ : GK K,
      d.val (τ₁ * τ₂ : GK K) = d.val τ₁ + d.val τ₂ := by
    intro τ₁ h₁ τ₂
    refine (d.property.2.1 τ₁ τ₂).trans ?_
    congr 1
    exact torsion_fixed_p E p h₁ _ (hd τ₂)
  have hd1 : d.val (1 : GK K) = 0 := by
    have hh := hom 1 (one_mem _) 1
    rw [mul_one] at hh
    exact add_left_cancel (a := d.val 1) (by rw [add_zero]; exact hh.symm)
  have hd_inv : ∀ τ ∈ F.fixingSubgroup, d.val (τ⁻¹ : GK K) = -d.val τ := by
    intro τ hτ
    have hh := hom τ⁻¹ (inv_mem hτ) τ
    rw [inv_mul_cancel, hd1] at hh
    exact eq_neg_of_add_eq_zero_left hh.symm
  have hd_pow : ∀ (k : ℕ) (τ : GK K), τ ∈ F.fixingSubgroup → d.val (τ ^ k : GK K) = k • d.val τ := by
    intro k τ hτ
    induction k with
    | zero => simpa using hd1
    | succ k ih =>
      rw [pow_succ', hom τ hτ, ih, succ_nsmul']
  let v₀ : torsionSubgroup E p := ⟨d.val σ, hd σ⟩
  have hv₀ : v₀ ≠ 0 := fun h ↦ hne (congrArg Subtype.val h)
  let B := Module.Basis.ofVectorSpace (ZMod p) (torsionSubgroup E p)
  have hrepr : B.repr v₀ ≠ 0 := fun h ↦ hv₀ (B.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ : ∃ i, B.repr v₀ i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext hall)
  let φ : torsionSubgroup E p →ₗ[ZMod p] ZMod p :=
    (B.repr v₀ i₀)⁻¹ • B.coord i₀
  have hφσ : φ v₀ = 1 := by
    simp only [φ, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hi₀
  have hφ_mul : ∀ τ₁ ∈ F.fixingSubgroup, ∀ τ₂ ∈ F.fixingSubgroup,
      φ ⟨d.val (τ₁ * τ₂ : GK K), hd _⟩ = φ ⟨d.val τ₁, hd τ₁⟩ + φ ⟨d.val τ₂, hd τ₂⟩ := by
    intro τ₁ h₁ τ₂ h₂
    have heq : (⟨d.val (τ₁ * τ₂ : GK K), hd _⟩ : torsionSubgroup E p) =
        ⟨d.val τ₁, hd τ₁⟩ + ⟨d.val τ₂, hd τ₂⟩ := Subtype.ext (hom τ₁ h₁ τ₂)
    rw [heq, map_add]
  have hφ_pow : ∀ (k : ℕ), φ ⟨d.val (σ ^ k : GK K), hd _⟩ = (k : ZMod p) := by
    intro k
    have heq : (⟨d.val (σ ^ k : GK K), hd _⟩ : torsionSubgroup E p) = k • v₀ := by
      apply Subtype.ext
      exact hd_pow k σ hσ
    rw [heq, map_nsmul, hφσ, nsmul_eq_mul, mul_one]
  let H' : Subgroup (GK K) :=
    { carrier := {τ | τ ∈ F.fixingSubgroup ∧ φ ⟨d.val τ, hd τ⟩ = 0}
      mul_mem' := fun {a b} ⟨ha, hφa⟩ ⟨hb, hφb⟩ ↦
        ⟨mul_mem ha hb, by rw [hφ_mul a ha b hb, hφa, hφb, add_zero]⟩
      one_mem' := ⟨one_mem _, by
        have : (⟨d.val (1 : GK K), hd 1⟩ : torsionSubgroup E p) = 0 := Subtype.ext hd1
        rw [this, map_zero]⟩
      inv_mem' := fun {a} ⟨ha, hφa⟩ ↦ ⟨inv_mem ha, by
        have heq : (⟨d.val (a⁻¹ : GK K), hd _⟩ : torsionSubgroup E p) = -⟨d.val a, hd a⟩ :=
          Subtype.ext (hd_inv a ha)
        rw [heq, map_neg, hφa, neg_zero]⟩ }
  have hH'_open : IsOpen (H' : Set (GK K)) := by
    have hset : (H' : Set (GK K)) = (F.fixingSubgroup : Set (GK K)) ∩
        ⋃ P : {P : torsionSubgroup E p // φ P = 0}, {τ : GK K | d.val τ = P.1.1} := by
      ext τ
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, H']
      constructor
      · rintro ⟨hτ, hφ⟩
        exact ⟨hτ, ⟨⟨d.val τ, hd τ⟩, hφ⟩, rfl⟩
      · rintro ⟨hτ, ⟨P, hP⟩, hτP⟩
        refine ⟨hτ, ?_⟩
        have : (⟨d.val τ, hd τ⟩ : torsionSubgroup E p) = P := Subtype.ext hτP
        rw [this, hP]
    rw [hset]
    exact (IntermediateField.fixingSubgroup_isOpen F).inter
      (isOpen_iUnion fun P ↦ d.property.1 P.1.1)
  let M : IntermediateField K (CK K) := IntermediateField.fixedField H'
  have hM_fix : M.fixingSubgroup = H' :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H', H'.isClosed_of_isOpen hH'_open⟩ : ClosedSubgroup (GK K))
  let g : Fin p → (M →ₐ[K] CK K) := fun k ↦ (σ ^ k.val).toAlgHom.comp M.val
  have hg_inj : Function.Injective g := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    have hfixM : σ ^ (j.val - i.val) ∈ M.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have heq := congrArg (fun f : M →ₐ[K] CK K ↦ f ⟨x, hx⟩) hij
      change (σ ^ i.val) x = (σ ^ j.val) x at heq
      have hpow : σ ^ j.val = σ ^ i.val * σ ^ (j.val - i.val) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow, AlgEquiv.mul_apply] at heq
      exact (σ ^ i.val).injective heq.symm
    rw [hM_fix] at hfixM
    have h0 : ((j.val - i.val : ℕ) : ZMod p) = 0 := by
      rw [← hφ_pow (j.val - i.val)]
      exact hfixM.2
    have hdvd : p ∣ j.val - i.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hlt : j.val - i.val < p := Nat.sub_lt_of_lt j.isLt
    have hsub0 : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Fin.ext (by omega)
  have hlin : LinearIndependent (CK K) (fun k : Fin p ↦ (g k).toLinearMap) :=
    (linearIndependent_algHom_toLinearMap K M (CK K)).comp g hg_inj
  obtain ⟨ζ, hζp, hζne1⟩ := exists_prim_root (K := K) p hp
  have hζF : ζ ∈ F := IntermediateField.subset_adjoin K _ (Or.inl (Or.inl hζp))
  have hζ_fix : ∀ τ ∈ F.fixingSubgroup, τ ζ = ζ := fun τ hτ ↦
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ ζ hζF
  have hsum_ne : (∑ k : Fin p, ζ ^ (p - k.val) • (g k).toLinearMap) ≠ 0 := by
    intro hzero
    have hcoeff := Fintype.linearIndependent_iff.mp hlin (fun k : Fin p ↦ ζ ^ (p - k.val)) hzero
      ⟨0, hp.pos⟩
    simp only [Nat.sub_zero, hζp] at hcoeff
    exact one_ne_zero hcoeff
  obtain ⟨x, hxne⟩ : ∃ x : M, (∑ k : Fin p, ζ ^ (p - k.val) • (g k).toLinearMap) x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hsum_ne (LinearMap.ext hall)
  set s : CK K := ∑ k : Fin p, ζ ^ (p - k.val) * (σ ^ k.val) (x : CK K) with hs_def
  have hs0 : s ≠ 0 := by
    rw [LinearMap.sum_apply] at hxne
    exact hxne
  have hσp_H : σ ^ p ∈ H' := ⟨pow_mem hσ p, by rw [hφ_pow p, ZMod.natCast_self]⟩
  have hσpx : (σ ^ p) (x : CK K) = (x : CK K) :=
    (IntermediateField.mem_fixedField_iff H' _).mp x.property (σ ^ p) hσp_H
  have hσs : σ s = ζ * s := by
    have h1 : σ s = ∑ k : Fin p, ζ ^ (p - k.val) * (σ ^ (k.val + 1)) (x : CK K) := by
      rw [hs_def, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_pow, hζ_fix σ hσ, pow_succ', AlgEquiv.mul_apply]
    have h2 : ζ * s = ∑ k : Fin p, ζ ^ (p - k.val + 1) * (σ ^ k.val) (x : CK K) := by
      rw [hs_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, pow_succ', mul_comm ζ]
    rw [h1, h2]
    let e : Fin p ≃ Fin p :=
      { toFun := fun k ↦ ⟨(k.val + 1) % p, Nat.mod_lt _ hp.pos⟩
        invFun := fun k ↦ ⟨(k.val + p - 1) % p, Nat.mod_lt _ hp.pos⟩
        left_inv := fun k ↦ by
          apply Fin.ext; dsimp
          by_cases hk : k.val + 1 < p
          · rw [Nat.mod_eq_of_lt hk]
            have : k.val + 1 + p - 1 = k.val + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          · have hk' : k.val + 1 = p := by omega
            rw [hk', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos one_pos)]
            omega
        right_inv := fun k ↦ by
          apply Fin.ext; dsimp
          by_cases hk : k.val = 0
          · rw [hk, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos one_pos)]
            have : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
            rw [this, Nat.mod_self]
          · have h1' : k.val + p - 1 = (k.val - 1) + p := by omega
            have hlt' : k.val - 1 < p := by omega
            rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
            have h2' : k.val - 1 + 1 = k.val := by omega
            rw [h2', Nat.mod_eq_of_lt k.isLt] }
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    by_cases hk : k.val + 1 < p
    · have hek : (e k).val = k.val + 1 := Nat.mod_eq_of_lt hk
      rw [hek]
      have hexp : p - (k.val + 1) + 1 = p - k.val := by omega
      rw [hexp]
    · have hk' : k.val + 1 = p := by omega
      have hek : (e k).val = 0 := by simp [e, hk']
      rw [hek, hk', hσpx, pow_zero, AlgEquiv.one_apply]
      have hexp1 : p - k.val = 1 := by omega
      rw [hexp1, pow_one, Nat.sub_zero, pow_succ, hζp, one_mul]
  have hconj : ∀ (k : ℕ) (h : GK K), h ∈ H' → (σ ^ k)⁻¹ * h * (σ ^ k) ∈ H' := by
    intro k h hh
    have hsk : σ ^ k ∈ F.fixingSubgroup := pow_mem hσ k
    refine ⟨mul_mem (mul_mem (inv_mem hsk) hh.1) hsk, ?_⟩
    rw [hφ_mul _ (mul_mem (inv_mem hsk) hh.1) _ hsk,
      hφ_mul _ (inv_mem hsk) _ hh.1, hh.2, add_zero]
    have hinv_eq : (⟨d.val ((σ ^ k)⁻¹ : GK K), hd _⟩ : torsionSubgroup E p) =
        -⟨d.val (σ ^ k : GK K), hd _⟩ := Subtype.ext (hd_inv _ hsk)
    rw [hinv_eq, map_neg, neg_add_cancel]
  have hs_H : ∀ h ∈ H', h s = s := by
    intro h hh
    rw [hs_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, hζ_fix h hh.1]
    congr 1
    have hfix := (IntermediateField.mem_fixedField_iff H' _).mp x.property _ (hconj k.val h hh)
    have h2 := congrArg (σ ^ k.val) hfix
    simpa [mul_assoc] using h2
  have hτs : ∀ τ ∈ F.fixingSubgroup, τ s = ζ ^ (φ ⟨d.val τ, hd τ⟩).val * s := by
    intro τ hτ
    set j : ℕ := (φ ⟨d.val τ, hd τ⟩).val with hj
    have hrem : (σ ^ j)⁻¹ * τ ∈ H' := by
      have hsj : σ ^ j ∈ F.fixingSubgroup := pow_mem hσ j
      refine ⟨mul_mem (inv_mem hsj) hτ, ?_⟩
      rw [hφ_mul _ (inv_mem hsj) _ hτ]
      have hinv_eq : (⟨d.val ((σ ^ j)⁻¹ : GK K), hd _⟩ : torsionSubgroup E p) =
          -⟨d.val (σ ^ j : GK K), hd _⟩ := Subtype.ext (hd_inv _ hsj)
      rw [hinv_eq, map_neg, hφ_pow j, ZMod.natCast_zmod_val, neg_add_cancel]
    have hσpow : ∀ m : ℕ, (σ ^ m) s = ζ ^ m * s := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hζ_fix σ hσ, hσs, pow_succ']
        ring
    have hτeq : τ = σ ^ j * ((σ ^ j)⁻¹ * τ) := by group
    rw [hτeq, AlgEquiv.mul_apply, hs_H _ hrem, hσpow j]
  have hspF : s ^ p ∈ F := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
    intro τ hτ
    rw [map_pow, hτs τ hτ, mul_pow, ← pow_mul, mul_comm _ p, pow_mul, hζp, one_pow, one_mul]
  have hσs_ne : σ s ≠ s := by
    rw [hσs]
    intro h
    have h1 : (ζ - 1) * s = 0 := by linear_combination h
    exact (mul_eq_zero.mp h1).elim (sub_ne_zero.mpr hζne1) hs0
  refine ⟨s, hs0, hspF, hσs_ne, fun τ hτ h0 ↦ ?_⟩
  have hφ0 : φ ⟨d.val τ, hd τ⟩ = 0 := by
    have : (⟨d.val τ, hd τ⟩ : torsionSubgroup E p) = 0 := Subtype.ext h0
    rw [this, map_zero]
  exact hs_H τ ⟨hτ, hφ0⟩

private def GoodPrimeP (E : Affine K) (p : ℕ) (F : IntermediateField K (CK K))
    [FiniteDimensional K F] (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  w.valuation F (algebraMap K F E.a₁) ≤ 1 ∧
  w.valuation F (algebraMap K F E.a₂) ≤ 1 ∧
  w.valuation F (algebraMap K F E.a₃) ≤ 1 ∧
  w.valuation F (algebraMap K F E.a₄) ≤ 1 ∧
  w.valuation F (algebraMap K F E.a₆) ≤ 1 ∧
  w.valuation F (algebraMap K F E.Δ) = 1 ∧
  w.valuation F (p : F) = 1

private lemma finite_not_goodPrimeP (E : Affine K) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (F : IntermediateField K (CK K)) [FiniteDimensional K F] :
    {w : HeightOneSpectrum (𝓞 F) | ¬ GoodPrimeP E p F w}.Finite := by
  have hle : ∀ x : F, {w : HeightOneSpectrum (𝓞 F) | ¬ w.valuation F x ≤ 1}.Finite := by
    intro x
    by_cases hx : x = 0
    · subst hx
      exact Set.finite_empty.subset fun w hw ↦ hw (by rw [map_zero]; exact zero_le)
    · exact (HeightOneSpectrum.finite_setOf_valuation_ne_one hx).subset fun w hw h1 ↦ hw h1.le
  have hΔ : algebraMap K F E.Δ ≠ 0 := (map_ne_zero _).mpr E.isUnit_Δ.ne_zero
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ((((((hle (algebraMap K F E.a₁)).union (hle (algebraMap K F E.a₂))).union
    (hle (algebraMap K F E.a₃))).union (hle (algebraMap K F E.a₄))).union
    (hle (algebraMap K F E.a₆))).union
    (HeightOneSpectrum.finite_setOf_valuation_ne_one hΔ)).union
    (HeightOneSpectrum.finite_setOf_valuation_ne_one hpF) |>.subset fun w hw ↦ ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  exact hw ⟨hcon.1.1.1.1.1.1, hcon.1.1.1.1.1.2, hcon.1.1.1.1.2, hcon.1.1.1.2,
    hcon.1.1.2, hcon.1.2, hcon.2⟩

/-- Transfer `LocalUnramP` to global `p`-divisibility at `w`. -/
private lemma radical_p_dvd (E : Affine K) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (hloc : LocalUnramP E p)
    (F : IntermediateField K (CK K)) [FiniteDimensional K F] [IsGalois K F]
    (d : locallyTrivialCocycles E) (hd : ∀ σ, p • d.val σ = 0)
    {s : CK K} (a : F) (ha : (a : CK K) = s ^ p) (ha0 : a ≠ 0)
    (hfix : ∀ τ ∈ F.fixingSubgroup, d.val τ = 0 → τ s = s)
    (w : HeightOneSpectrum (𝓞 F)) (hgood : GoodPrimeP E p F w) :
    (p : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero (Units.mk0 a ha0)) := by
  obtain ⟨v, j, A, hA, hint, hlt⟩ := exists_centred_valuation F w
  set val := A.valuation with hval
  let u : Valuation F A.ValueGroup :=
    val.comap ((j : CK K →+* AlgebraicClosure (v.adicCompletion K)).comp (algebraMap F (CK K)))
  have hu : ∀ z : F, u z = val (j (z : CK K)) := fun _ ↦ rfl
  have hle_u : ∀ z : F, w.valuation F z ≤ 1 → u z ≤ 1 := fun z hz ↦
    (le_one_of_valuation_le_one w u hint hlt hz).1
  have heq1_u : ∀ z : F, w.valuation F z = 1 → u z = 1 := fun z hz ↦
    (le_one_of_valuation_le_one w u hint hlt hz.le).2.2 hz
  have hK : ∀ q : K, u (algebraMap K F q) =
      val (algebraMap K (AlgebraicClosure (v.adicCompletion K)) q) := by
    intro q
    rw [hu]
    change val (j (algebraMap K (CK K) q)) = _
    rw [j.commutes]
  have ha₁ : val (algebraMap K _ E.a₁) ≤ 1 := hK E.a₁ ▸ hle_u _ hgood.1
  have ha₂ : val (algebraMap K _ E.a₂) ≤ 1 := hK E.a₂ ▸ hle_u _ hgood.2.1
  have ha₃ : val (algebraMap K _ E.a₃) ≤ 1 := hK E.a₃ ▸ hle_u _ hgood.2.2.1
  have ha₄ : val (algebraMap K _ E.a₄) ≤ 1 := hK E.a₄ ▸ hle_u _ hgood.2.2.2.1
  have ha₆ : val (algebraMap K _ E.a₆) ≤ 1 := hK E.a₆ ▸ hle_u _ hgood.2.2.2.2.1
  have hΔ : val (algebraMap K _ E.Δ) = 1 := hK E.Δ ▸ heq1_u _ hgood.2.2.2.2.2.1
  have hpv : val (p : AlgebraicClosure (v.adicCompletion K)) = 1 := by
    have h1 : u (p : F) = 1 := heq1_u _ hgood.2.2.2.2.2.2
    rw [hu] at h1
    have h2 : ((p : F) : CK K) = (p : CK K) := map_natCast (algebraMap F (CK K)) p
    rw [h2, map_natCast] at h1
    exact h1
  let Floc : IntermediateField (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) :=
    IntermediateField.adjoin (v.adicCompletion K) (Set.range fun z : F ↦ j (z : CK K))
  have hFloc_fin : FiniteDimensional (v.adicCompletion K) Floc := by
    let B := Module.finBasis K F
    have hsub : Floc ≤ IntermediateField.adjoin (v.adicCompletion K)
        (Set.range fun i ↦ j (B i : CK K)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, rfl⟩
      dsimp only
      have hz : z = ∑ i, B.repr z i • B i := (B.sum_repr z).symm
      rw [hz, AddSubmonoidClass.coe_finsetSum, map_sum]
      refine sum_mem fun i _ ↦ ?_
      have hsmul : ((B.repr z i • B i : F) : CK K) = algebraMap K (CK K) (B.repr z i) * (B i : CK K) := by
        rw [Algebra.smul_def]; rfl
      rw [hsmul, map_mul, j.commutes]
      refine mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      rw [IsScalarTower.algebraMap_apply K (v.adicCompletion K)]
      exact IntermediateField.algebraMap_mem _ _
    have : FiniteDimensional (v.adicCompletion K)
        (IntermediateField.adjoin (v.adicCompletion K) (Set.range fun i ↦ j (B i : CK K))) :=
      IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
    exact Module.Finite.of_injective (IntermediateField.inclusion hsub).toLinearMap
      (IntermediateField.inclusion hsub).injective
  obtain ⟨Q, _, _, hQcoc⟩ := local_kummer_point d hd (d.property.2.2.2 v) j
  have hs0 : s ≠ 0 := fun h ↦ ha0 (Subtype.ext (by rw [ha, h, zero_pow hp.ne_zero]; rfl))
  have hjs0 : j s ≠ 0 := (map_ne_zero j).mpr hs0
  have hjsp : (j s) ^ p ∈ Floc := by
    rw [← map_pow, ← ha]
    exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  have hcompat : ∀ τ : Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)),
      ∃ σ : GK K, ∀ x, τ (j x) = j (σ x) := by
    intro τ
    let _ : Algebra (CK K) (AlgebraicClosure (v.adicCompletion K)) := j.toRingHom.toAlgebra
    let _ : IsScalarTower K (CK K) (AlgebraicClosure (v.adicCompletion K)) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
    exact ⟨(τ.restrictScalars K).restrictNormal (CK K),
      fun x ↦ ((τ.restrictScalars K).restrictNormal_commutes (CK K) x).symm⟩
  have hpt : ∀ τ : Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)),
      τ ∈ Floc.fixingSubgroup →
      p • (Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom Q - Q) = 0 := by
    intro τ _
    obtain ⟨σ, hσ⟩ := hcompat τ
    rw [← hQcoc τ σ hσ, ← map_nsmul, hd σ, map_zero]
  have hfix_loc : ∀ τ : Gal(AlgebraicClosure (v.adicCompletion K)/(v.adicCompletion K)),
      τ ∈ Floc.fixingSubgroup →
      Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom Q = Q → τ (j s) = j s := by
    intro τ hτ hτQ
    obtain ⟨σ, hσ⟩ := hcompat τ
    have hσF : σ ∈ F.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      have hτz : τ (j z) = j z :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ (j z)
          (IntermediateField.subset_adjoin _ _ ⟨⟨z, hz⟩, rfl⟩)
      exact j.injective ((hσ z).symm.trans hτz)
    have hjd0 : Affine.Point.map (W' := E) j (d.val σ) = 0 := by
      rw [hQcoc τ σ hσ, hτQ, sub_self]
    have hd0 : d.val σ = 0 := by
      cases hdv : d.val σ with
      | zero => rfl
      | some x y h =>
        rw [hdv, Affine.Point.map_some] at hjd0
        cases hjd0
    rw [hσ s, hfix σ hσF hd0]
  obtain ⟨c, hc0, hvc⟩ :=
    hloc v A hA ha₁ ha₂ ha₃ ha₄ ha₆ hΔ hpv Floc hFloc_fin Q (j s) hjs0 hjsp hpt hfix_loc
  obtain ⟨b, hb0, hb⟩ :=
    exists_global_same_valuation v A hA j F c.property (Subtype.coe_ne_coe.mpr hc0)
  refine dvd_valuation_of_pow w u hint hlt (Units.mk0 a ha0) (Units.mk0 b hb0) ?_
  change val (j (a : CK K)) = val (j (b : CK K)) ^ p
  rw [ha, map_pow, hvc, hb]

/-- Single finite extension `N / K` splitting all locally trivial `p`-torsion cocycles. -/
private lemma exists_common_splitting_field_p (E : Affine K) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (hfinT : Finite {P : Affine.Point (E⁄(CK K)) // p • P = 0})
    (hloc : LocalUnramP E p) :
    ∃ N : IntermediateField K (CK K), FiniteDimensional K N ∧
      ∀ d : locallyTrivialCocycles E, (∀ σ, p • d.val σ = 0) →
        ∀ σ ∈ N.fixingSubgroup, d.val σ = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set F := divFieldP E p with hF
  have : FiniteDimensional K F := divFieldP_finiteDimensional E p hp hfinT
  have : Normal K F := divFieldP_normal E p
  have : IsGalois K F := IsGalois.mk
  let S : Set (HeightOneSpectrum (𝓞 F)) := {w | ¬ GoodPrimeP E p F w}
  have hS : S.Finite := finite_not_goodPrimeP E p hp F
  let Sel := selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p)
  have hfin : Finite Sel := finite_selmerGroup_of_numberField F S p hS
  let rep : Sel → Fˣ := fun m ↦ Quotient.out m.val
  have hrep : ∀ m : Sel, (QuotientGroup.mk (rep m) :
      Fˣ ⧸ (powMonoidHom p : Fˣ →* _).range) = m.val :=
    fun m ↦ QuotientGroup.out_eq' _
  have hroot : ∀ m : Sel, ∃ r : CK K, r ^ p = (((rep m : Fˣ) : F) : CK K) :=
    fun m ↦ IsAlgClosed.exists_pow_nat_eq _ hp.pos
  choose r hr using hroot
  have : FiniteDimensional K (IntermediateField.adjoin K (Set.range r)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  refine ⟨F ⊔ IntermediateField.adjoin K (Set.range r), inferInstance, fun d hd σ hσ ↦ ?_⟩
  by_contra hne
  have hσF : σ ∈ F.fixingSubgroup := IntermediateField.fixingSubgroup_antitone le_sup_left hσ
  obtain ⟨s, hs0, hsp, hσs, hfix⟩ := exists_descent_radical_p E p hp d hd σ hσF hne
  let a : F := ⟨s ^ p, hsp⟩
  have ha0 : a ≠ 0 := fun h ↦ hs0 (pow_eq_zero_iff hp.ne_zero |>.mp (congrArg Subtype.val h))
  have hmem : (QuotientGroup.mk (Units.mk0 a ha0) :
      Fˣ ⧸ (powMonoidHom p : Fˣ →* _).range) ∈ Sel := by
    refine fun w hw ↦ ?_
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    exact_mod_cast radical_p_dvd E p hp hloc F d hd a rfl ha0 hfix w (not_not.mp hw)
  have heq := hrep ⟨_, hmem⟩
  rw [QuotientGroup.eq] at heq
  obtain ⟨q, hq⟩ := heq
  set m : Sel := ⟨_, hmem⟩ with hm
  have hq' : ((q : F) : CK K) ^ p * (((rep m : Fˣ) : F) : CK K) = s ^ p := by
    have h1' := congrArg (fun t : Fˣ ↦ ((t : F) : CK K)) hq
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0, IntermediateField.coe_pow, IntermediateField.coe_mul,
      IntermediateField.coe_inv] at h1'
    have hne' : (((rep m : Fˣ) : F) : CK K) ≠ 0 := fun h ↦ Units.ne_zero (rep m) (Subtype.ext h)
    rw [h1']
    field_simp
    rfl
  have hsN : s ∈ F ⊔ IntermediateField.adjoin K (Set.range r) := by
    have hrN : r m ∈ F ⊔ IntermediateField.adjoin K (Set.range r) :=
      (le_sup_right : _ ≤ F ⊔ _) (IntermediateField.subset_adjoin K _ ⟨m, rfl⟩)
    have hqN : ((q : F) : CK K) ∈ F ⊔ IntermediateField.adjoin K (Set.range r) :=
      (le_sup_left : F ≤ _) (q : F).property
    have hqr0 : ((q : F) : CK K) * r m ≠ 0 := by
      intro h0
      have : s ^ p = 0 := by rw [← hq', ← hr m, ← mul_pow, h0, zero_pow hp.ne_zero]
      exact hs0 (pow_eq_zero_iff hp.ne_zero |>.mp this)
    have hrat_pow : (s / (((q : F) : CK K) * r m)) ^ p = 1 := by
      rw [div_pow, mul_pow, hr m, hq', div_self (pow_ne_zero p hs0)]
    have hratF : s / (((q : F) : CK K) * r m) ∈ F :=
      IntermediateField.subset_adjoin K _ (Or.inl (Or.inl hrat_pow))
    have hratN : s / (((q : F) : CK K) * r m) ∈ F ⊔ IntermediateField.adjoin K (Set.range r) :=
      (le_sup_left : F ≤ _) hratF
    have hseq : s = (s / (((q : F) : CK K) * r m)) * (((q : F) : CK K) * r m) :=
      (div_mul_cancel₀ s hqr0).symm
    rw [hseq]
    exact mul_mem hratN (mul_mem hqN hrN)
  exact hσs ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ s hsN)

private lemma finite_shaMultiple_p (E : Affine K) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (hsurj : Function.Surjective (fun P : Affine.Point (E⁄(CK K)) ↦ p • P))
    (hfinT : Finite {P : Affine.Point (E⁄(CK K)) // p • P = 0})
    (hloc : LocalUnramP E p) :
    Finite {a : sha E // shaMultiple p a = shaZero E} := by
  obtain ⟨N, hNfin, hvanish⟩ := exists_common_splitting_field_p E p hp hfinT hloc
  have : FiniteDimensional K N := hNfin
  have : Finite (GK K ⧸ N.fixingSubgroup) :=
    Nat.finite_of_card_ne_zero (by
      change N.fixingSubgroup.index ≠ 0
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
      exact Module.finrank_pos.ne')
  have hfinD : Finite {d : locallyTrivialCocycles E // ∀ σ, p • d.val σ = 0} := by
    refine Finite.of_injective (β := GK K ⧸ N.fixingSubgroup → {P : Affine.Point (E⁄(CK K)) // p • P = 0})
      (fun d q ↦ ⟨d.val.val q.out, d.property q.out⟩) fun d d' hdd ↦ ?_
    have key (d : {d : locallyTrivialCocycles E // ∀ σ, p • d.val σ = 0}) (σ : GK K) :
        d.val.val (QuotientGroup.mk σ : GK K ⧸ N.fixingSubgroup).out = d.val.val σ := by
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul N.fixingSubgroup σ
      have h := d.val.property.2.1 σ k.val
      rw [hvanish d.val d.property k.val k.property, map_zero, add_zero] at h
      exact (congrArg d.val.val hk).trans h
    apply Subtype.ext
    apply Subtype.ext
    funext σ
    rw [← key d σ, ← key d' σ]
    exact congrArg Subtype.val (congrFun hdd (QuotientGroup.mk σ))
  refine Set.finite_coe_iff.mpr ((Set.finite_range fun d : {d : locallyTrivialCocycles E //
    ∀ σ, p • d.val σ = 0} ↦ (Quot.mk _ d.val : sha E)).subset fun a ha ↦ ?_)
  change shaMultiple p a = shaZero E at ha
  revert ha
  refine Quot.inductionOn a fun c ha ↦ ?_
  obtain ⟨P, hP⟩ := (sha_eq_iff (multipleCocycle p c) (zeroCocycle E)).mp ha
  obtain ⟨Q, rfl⟩ := hsurj P
  refine ⟨⟨shiftCocycle c Q, fun σ ↦ ?_⟩, (sha_eq_iff _ _).mpr ⟨-Q, fun σ ↦ ?_⟩⟩
  · change p • (c.val σ - (_ - Q)) = 0
    have hp' : p • c.val σ = Affine.Point.map (W' := E) σ.toAlgHom (p • Q) - p • Q := by
      simpa [multipleCocycle, zeroCocycle] using hP σ
    simp only [nsmul_sub, hp', map_nsmul, sub_self]
  · change c.val σ - (_ - Q) - c.val σ = _
    rw [map_neg]
    abel

end PrimePDescent

/-- Multiplication-by-`p` on `E(ℚ̄)` is surjective and `E[p](ℚ̄)` is finite. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    Function.Surjective (fun P : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)) ↦ p • P) ∧
    Finite {P : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure ℚ)) // p • P = 0}

/-- Good-reduction local unramifiedness of `p`-division points at primes `v ∤ p Δ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
  ∀ (v : HeightOneSpectrum (𝓞 ℚ))
    (A : ValuationSubring (AlgebraicClosure (v.adicCompletion ℚ))),
    (A.comap (algebraMap (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)))).toSubring =
      (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)).range →
    A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₁) ≤ 1 →
    A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₂) ≤ 1 →
    A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₃) ≤ 1 →
    A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₄) ≤ 1 →
    A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.a₆) ≤ 1 →
    A.valuation (algebraMap ℚ (AlgebraicClosure (v.adicCompletion ℚ)) E.Δ) = 1 →
    A.valuation (p : AlgebraicClosure (v.adicCompletion ℚ)) = 1 →
  ∀ (F : IntermediateField (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))),
    FiniteDimensional (v.adicCompletion ℚ) F →
  ∀ (Q : WeierstrassCurve.Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion ℚ))))
    (s : AlgebraicClosure (v.adicCompletion ℚ)),
    s ≠ 0 → s ^ p ∈ F →
    (∀ τ : Gal(AlgebraicClosure (v.adicCompletion ℚ)/(v.adicCompletion ℚ)),
      τ ∈ F.fixingSubgroup →
      p • (Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom Q - Q) = 0) →
    (∀ τ : Gal(AlgebraicClosure (v.adicCompletion ℚ)/(v.adicCompletion ℚ)),
      τ ∈ F.fixingSubgroup →
      Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom Q = Q → τ s = s) →
    ∃ c : F, c ≠ 0 ∧
      A.valuation (s ^ p) = A.valuation (c : AlgebraicClosure (v.adicCompletion ℚ)) ^ p

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 E _ p hp
  exact BSDResearch.ShaBridge.finite_registry_torsion_of_explicit E p
    (finite_shaMultiple_p E p hp (h1 E p hp).1 (h1 E p hp).2 (h2 E p hp))

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1
