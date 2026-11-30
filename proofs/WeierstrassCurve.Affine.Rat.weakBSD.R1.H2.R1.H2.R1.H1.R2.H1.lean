import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2
import Mathlib

/-! Finiteness of `Ш(E)[p]` for prime `p` on an elliptic curve over `ℚ`. -/

namespace OMA_ShaP

noncomputable section Shared
open NumberField IsDedekindDomain WeierstrassCurve
open scoped Classical

abbrev H1S := HeightOneSpectrum
abbrev IF := IntermediateField
abbrev FD := FiniteDimensional
abbrev VSR := ValuationSubring
abbrev alg (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S] := algebraMap R S
abbrev CK (K : Type*) [Field K] := AlgebraicClosure K
abbrev GK (K : Type*) [Field K] := Gal(CK K / K)
abbrev Vc {K : Type*} [Field K] [NumberField K] (v : H1S (𝓞 K)) := v.adicCompletion K
abbrev Rc {K : Type*} [Field K] [NumberField K] (v : H1S (𝓞 K)) := v.adicCompletionIntegers K
abbrev GoodA {K : Type*} [Field K] [NumberField K] (v : H1S (𝓞 K)) (A : VSR (CK (Vc v))) : Prop :=
  (A.comap (alg (Vc v) (CK (Vc v)))).toSubring = (alg (Rc v) (Vc v)).range
abbrev EP {K : Type*} [Field K] (E : Affine K) (L : Type*) [Field L] [Algebra K L] := Affine.Point (E⁄L)
abbrev pMap {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] {E : Affine K}
    (f : L →ₐ[K] M) := Affine.Point.map (W' := E) f

abbrev vA {K : Type*} [Field K] (A : VSR K) := A.valuation
lemma sext {α : Type*} {p : α → Prop} {a b : Subtype p} (h : a.1 = b.1) : a = b := Subtype.ext h
lemma cA {α β : Type*} (f : α → β) {a b : α} (h : a = b) : f a = f b := congrArg f h
lemma sval {α : Type*} {p : α → Prop} {a b : Subtype p} (h : a = b) : a.1 = b.1 := congrArg Subtype.val h
lemma isInt {R S : Type*} [CommRing R] [Ring S] [Algebra R S] [Algebra.IsIntegral R S] (x : S) :
    IsIntegral R x := Algebra.IsIntegral.isIntegral x
lemma v_le1 {K : Type*} [Field K] {A : VSR K} {x : K} :
    vA A x ≤ 1 ↔ x ∈ A := ValuationSubring.valuation_le_one_iff A x
lemma v_pos {K : Type*} [Field K] {A : VSR K} {x : K} (h : x ≠ 0) :
    0 < vA A x := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h)
lemma vneg {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (x : K) :
    v (-x) = v x := Valuation.map_neg v x

lemma vA_le {K : Type*} [Field K] [NumberField K] (v : H1S (𝓞 K)) (A : VSR (CK (Vc v)))
    (hA : GoodA v A) (y : Vc v) : vA A (alg (Vc v) (CK (Vc v)) y) ≤ 1 ↔ Valued.v y ≤ 1 := by
  rw [v_le1]; have h : y ∈ (A.comap (alg (Vc v) (CK (Vc v)))).toSubring ↔ y ∈ (alg (Rc v) (Vc v)).range := by rw [hA]
  exact ⟨fun hy => by obtain ⟨r, rfl⟩ := h.mp hy; exact r.2, fun hy => h.mpr ⟨⟨y, hy⟩, rfl⟩⟩

lemma vA_lt {K : Type*} [Field K] [NumberField K] (v : H1S (𝓞 K)) (A : VSR (CK (Vc v)))
    (hA : GoodA v A) (y : Vc v) : vA A (alg (Vc v) (CK (Vc v)) y) < 1 ↔ Valued.v y < 1 := by
  by_cases hy : y = 0; · subst hy; simp
  have h := vA_le v A hA y⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀ (v_pos ((map_ne_zero _).mpr hy)),
    map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy))] at h
  rw [← not_le, ← not_le, h]

def GoodE {K : Type*} [Field K] [NumberField K] {v : H1S (𝓞 K)}
    (A : VSR (CK (Vc v))) (E : Affine K) (p : ℕ) : Prop :=
  vA A (alg K (CK (Vc v)) E.a₁) ≤ 1 ∧ vA A (alg K (CK (Vc v)) E.a₂) ≤ 1 ∧
  vA A (alg K (CK (Vc v)) E.a₃) ≤ 1 ∧ vA A (alg K (CK (Vc v)) E.a₄) ≤ 1 ∧
  vA A (alg K (CK (Vc v)) E.a₆) ≤ 1 ∧ vA A (alg K (CK (Vc v)) E.Δ) = 1 ∧
  vA A (p : CK (Vc v)) = 1

def LocUnr {K : Type*} [Field K] [NumberField K] (E : Affine K) (p : ℕ) : Prop :=
  ∀ (v : H1S (𝓞 K)) (A : VSR (CK (Vc v))), GoodA v A → GoodE A E p →
  ∀ (F : IF (Vc v) (CK (Vc v))), FD (Vc v) F →
  ∀ (Q : EP E (CK (Vc v))) (s : CK (Vc v)), s ≠ 0 → s ^ p ∈ F →
    (∀ τ : Gal(CK (Vc v) / Vc v), τ ∈ F.fixingSubgroup → p • (pMap (τ.restrictScalars K).toAlgHom Q - Q) = 0) →
    (∀ τ : Gal(CK (Vc v) / Vc v), τ ∈ F.fixingSubgroup → pMap (τ.restrictScalars K).toAlgHom Q = Q → τ s = s) →
    ∃ c : F, c ≠ 0 ∧ vA A (s ^ p) = vA A (c : CK (Vc v)) ^ p

end Shared

namespace H1
open Polynomial WeierstrassCurve
open Finset (range sum_congr prod_congr univ mem_univ)
open WeierstrassCurve.Affine (Point CoordinateRing equation_iff negY addX addY negAddY slope_of_X_ne slope_of_Y_ne)
open WeierstrassCurve.Affine.Point (add_self_of_Y_ne add_self_of_Y_eq add_of_X_ne neg_some)
open scoped Polynomial Polynomial.Bivariate

variable {Ω : Type*} [Field Ω]

noncomputable abbrev divU (W : Affine Ω) (n : ℤ) : W.CoordinateRing := CoordinateRing.mk W (W.ψ n)
noncomputable abbrev ψe (W : Affine Ω) (x y : Ω) (n : ℤ) : Ω := (W.ψ n).evalEval x y

lemma ward [CharZero Ω] (W : Affine Ω) (m n : ℤ) :
    divU W (m + n) * divU W (m - n) =
      divU W (m + 1) * divU W (m - 1) * divU W n ^ 2 - divU W (n + 1) * divU W (n - 1) * divU W m ^ 2 := by
  let u := divU W
  have hu0 : u 0 = 0 := by simp [u, divU]
  have hu1 : u 1 = 1 := by simp [u, divU]
  have hneg (k) : u (-k) = -u k := by simp [u, divU]
  have hodd (k) : u (2 * k + 1) = u (k + 2) * u k ^ 3 - u (k - 1) * u (k + 1) ^ 3 := by simp only [u, divU, W.ψ_odd, map_sub, map_mul, map_pow]
  have hev (k) : u (2 * k) * u 2 = u (k - 1) ^ 2 * u k * u (k + 2) - u (k - 2) * u k * u (k + 1) ^ 2 := by
    simpa only [u, divU, W.ψ_two, map_sub, map_mul, map_pow] using cA (CoordinateRing.mk W) (W.ψ_even k)
  have hu2 : u 2 ≠ 0 := fun h => by
    have hsq : u 2 ^ 2 = CoordinateRing.mk W (C (W.ΨSq 2)) := by change CoordinateRing.mk W (W.ψ 2) ^ 2 = _; rw [CoordinateRing.mk_ψ, CoordinateRing.mk_Ψ_sq]
    rw [h, zero_pow two_ne_zero] at hsq
    have h0 : W.ΨSq 2 • (1 : W.CoordinateRing) + (0 : Polynomial Ω) • CoordinateRing.mk W Y = 0 := by rw [CoordinateRing.smul, mul_one, zero_smul, add_zero]; exact hsq.symm
    exact W.ΨSq_ne_zero (by norm_num : ((2 : ℤ) : Ω) ≠ 0) (CoordinateRing.smul_basis_eq_zero h0).1
  have e1 (z : ℤ) : z + 1 + 1 = z + 2 := by ring
  have e2 (z : ℤ) : z + 1 - 1 = z := by ring
  have e3 (z : ℤ) : z - 1 + 1 = z := by ring
  have e4 (z : ℤ) : z - 1 - 1 = z - 2 := by ring
  let P (a b : ℤ) : Prop := u (a + b) * u (a - b) = u (a + 1) * u (a - 1) * u b ^ 2 - u (b + 1) * u (b - 1) * u a ^ 2
  have hnat : ∀ s : ℕ, ∀ a b : ℤ, 0 ≤ b → b ≤ a → a + b = s → P a b := fun s => by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b hb hba hs
      have I (x y : ℤ) (h : 0 ≤ y ∧ y ≤ x ∧ x + y < a + b) : P x y := ih (x + y).toNat (by omega) x y h.1 h.2.1 (by omega)
      by_cases hb0 : b = 0; · subst b; simp [P, hu0, hu1, hneg, sq]
      by_cases hb1 : b = 1; · subst b; simp [P, hu0, hu1]
      by_cases hab : a = b; · subst a; simp [P, hu0]
      by_cases hd1 : a = b + 1
      · subst a; dsimp [P]; rw [show b + 1 + b = 2 * b + 1 by ring, show b + 1 - b = 1 by ring, e1, e2, hu1, hodd]; ring
      by_cases hd2 : a = b + 2
      · subst a; dsimp [P]; have h := hev (b + 1); simp only [e1, e2, show b + 1 - 2 = b - 1 by ring, show b + 1 + 2 = b + 3 by ring] at h
        rw [show b + 2 + b = 2 * (b + 1) by ring, show b + 2 - b = 2 by ring, show b + 2 + 1 = b + 3 by ring, show b + 2 - 1 = b + 1 by ring, h]; ring
      by_cases hpar : (a + b) % 2 = 1
      · set k := (a + b) / 2; set t := (a - b) / 2
        have hpr := I (k + 1) (t + 1) (by omega); have hqs := I k t (by omega)
        have hps := I (k + 1) t (by omega); have hqr := I k (t + 1) (by omega)
        have hpq := hodd k; have hrs := hodd t; dsimp [P] at hpr hqs hps hqr ⊢; simp only [e1, e2] at hpr hps hqr
        rw [show a + b = 2 * k + 1 by omega, show a - b = 2 * t + 1 by omega, show a + 1 = k + 1 + (t + 1) by omega,
          show a - 1 = k + t by omega, show b + 1 = k + 1 - t by omega, show b - 1 = k - (t + 1) by omega]
        have hn1 : u b ^ 2 = u (k + 1 - (t + 1)) * u (k - t) := by rw [show k + 1 - (t + 1) = b by omega, show k - t = b by omega, sq]
        have hm1 : u a ^ 2 = u (k + 1 + t) * u (k + (t + 1)) := by rw [show k + 1 + t = a by omega, show k + (t + 1) = a by omega, sq]
        rw [hn1, hm1, hpq, hrs,
          show u (k + 1 + (t + 1)) * u (k + t) * (u (k + 1 - (t + 1)) * u (k - t)) = (u (k + 1 + (t + 1)) * u (k + 1 - (t + 1))) * (u (k + t) * u (k - t)) by ring,
          show u (k + 1 - t) * u (k - (t + 1)) * (u (k + 1 + t) * u (k + (t + 1))) = (u (k + 1 + t) * u (k + 1 - t)) * (u (k + (t + 1)) * u (k - (t + 1))) by ring,
          hpr, hqs, hps, hqr]; ring
      · apply mul_right_cancel₀ (pow_ne_zero 2 hu2)
        by_cases hb2 : b = 2
        · subst b; set j := a / 2; have ha : a = 2 * j := by omega
          have he1 := hev (j + 1); have he2 := hev (j - 1); have he0 := hev j; have ho0 := hodd j; have ho1 := hodd (j - 1)
          have hp1 := I (j + 1) 2 (by omega); have hp0 := I j 2 (by omega); have hm1 := I (j - 1) 2 (by omega)
          dsimp [P] at hp1 hp0 hm1 ⊢
          simp only [e1, e2, e3, e4, show j + 1 + 2 = j + 3 by ring, show j + 1 - 2 = j - 1 by ring,
            show j - 1 + 2 = j + 1 by ring, show j - 1 - 2 = j - 3 by ring, hu1] at hp1 hp0 hm1 he1 he2 ho1 ⊢
          rw [show a + 2 = 2 * (j + 1) by omega, show a - 2 = 2 * (j - 1) by omega, show a + 1 = 2 * j + 1 by omega, show a - 1 = 2 * (j - 1) + 1 by omega, ha]
          rw [show u (2 * (j + 1)) * u (2 * (j - 1)) * u 2 ^ 2 = (u (2 * (j + 1)) * u 2) * (u (2 * (j - 1)) * u 2) by ring,
            show (u (2 * j + 1) * u (2 * (j - 1) + 1) * u 2 ^ 2 - u 3 * 1 * u (2 * j) ^ 2) * u 2 ^ 2 =
              u (2 * j + 1) * u (2 * (j - 1) + 1) * u 2 ^ 4 - u 3 * (u (2 * j) * u 2) ^ 2 by ring,
            he1, he2, he0, ho0, ho1,
            show (u j ^ 2 * u (j + 1) * u (j + 3) - u (j - 1) * u (j + 1) * u (j + 2) ^ 2) *
                (u (j - 2) ^ 2 * u (j - 1) * u (j + 1) - u (j - 3) * u (j - 1) * u j ^ 2) =
                (u j ^ 2 * (u (j + 3) * u (j - 1)) - u (j - 1) ^ 2 * u (j + 2) ^ 2) *
                (u (j - 2) ^ 2 * u (j + 1) ^ 2 - u j ^ 2 * (u (j + 1) * u (j - 3))) by ring, hp1, hm1]
          linear_combination (u j ^ 3 * u 2 ^ 2 * (u (j + 2) * u (j - 1) ^ 2 + u (j - 2) * u (j + 1) ^ 2) -
            (u (j + 1) * u (j - 1)) ^ 2 * (u (j + 2) * u (j - 2) + u (j + 1) * u (j - 1) * u 2 ^ 2 + u 3 * u j ^ 2)) * hp0
        · set k := (a + b) / 2; set t := (a - b) / 2
          have hpr := I (k + 1) (t + 1) (by omega); have hqs := I (k - 1) (t - 1) (by omega)
          have hps := I (k + 1) (t - 1) (by omega); have hqr := I (k - 1) (t + 1) (by omega)
          have ha2 := I a 2 (by omega); have hb2' := I b 2 (by omega)
          dsimp only [P] at hpr hqs hps hqr ha2 hb2' ⊢; simp only [e1, e2, e3, e4] at hpr hqs hps hqr
          rw [show k + 1 + (t + 1) = a + 2 by omega, show k + 1 - (t + 1) = b by omega] at hpr
          rw [show k - 1 + (t - 1) = a - 2 by omega, show k - 1 - (t - 1) = b by omega] at hqs
          rw [show k + 1 + (t - 1) = a by omega, show k + 1 - (t - 1) = b + 2 by omega] at hps
          rw [show k - 1 + (t + 1) = a by omega, show k - 1 - (t + 1) = b - 2 by omega] at hqr
          rw [show (2 : ℤ) - 1 = 1 by norm_num, hu1] at ha2 hb2'
          rw [show a + b = 2 * k by omega, show a - b = 2 * t by omega,
            show u (2 * k) * u (2 * t) * u 2 ^ 2 = (u (2 * k) * u 2) * (u (2 * t) * u 2) by ring,
            show (u (2 * k) * u 2) * (u (2 * t) * u 2) = (u (a + 2) * u b) * (u (a - 2) * u b) - (u a * u (b + 2)) * (u a * u (b - 2)) by rw [hev k, hev t, hpr, hqs, hps, hqr]; ring]
          linear_combination u b ^ 2 * ha2 - u a ^ 2 * hb2'
  have hSw {x y} (h : P x y) : P y x := by dsimp only [P] at h ⊢; rw [add_comm y x, show y - x = -(x - y) by ring, hneg]; linear_combination -h
  have hL {x y} (h : P x y) : P (-x) y := by
    dsimp only [P] at h ⊢; rw [show -x + y = -(x - y) by ring, show -x - y = -(x + y) by ring, show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring]
    simp only [hneg]; linear_combination h
  have hge (a b : ℕ) : P a b :=
    (le_total (b : ℤ) a).elim (fun h => hnat (a + b) a b (Nat.cast_nonneg _) h (by omega)) fun h => hSw (hnat (b + a) b a (Nat.cast_nonneg _) h (by omega))
  rcases Int.natAbs_eq m with hm | hm <;> rcases Int.natAbs_eq n with hn | hn <;> rw [hm, hn]
  · exact hge _ _
  · exact hSw (hL (hSw (hge _ _)))
  · exact hL (hge _ _)
  · exact hSw (hL (hSw (hL (hge _ _))))

lemma ev2 (x y : Ω) (f : Polynomial (Polynomial Ω)) : f.eval₂ (evalRingHom x) y = f.evalEval x y := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [eval₂_add, evalEval_add, hp, hq]
  | monomial n p => simp [eval₂_monomial, evalEval, eval_monomial, eval_mul, eval_pow, eval_C]

noncomputable def evalPt (W : Affine Ω) {x y : Ω} (hEq : W.Equation x y) : W.CoordinateRing →+* Ω :=
  AdjoinRoot.lift (evalRingHom x) y (by rwa [ev2])

lemma evMk (W : Affine Ω) {x y : Ω} (hEq : W.Equation x y) (f : Polynomial (Polynomial Ω)) :
    evalPt W hEq (CoordinateRing.mk W f) = f.evalEval x y := by rw [evalPt, AdjoinRoot.lift_mk, ev2]

lemma eward [CharZero Ω] (W : Affine Ω) {x y : Ω} (hEq : W.Equation x y) (m n : ℤ) :
    ψe W x y (m + n) * ψe W x y (m - n) =
      ψe W x y (m + 1) * ψe W x y (m - 1) * ψe W x y n ^ 2 - ψe W x y (n + 1) * ψe W x y (n - 1) * ψe W x y m ^ 2 := by
  simpa only [divU, ψe, map_sub, map_mul, map_pow, evMk] using cA (evalPt W hEq) (ward W m n)

lemma esq (W : Affine Ω) {x y : Ω} (hEq : W.Equation x y) (n : ℤ) : ψe W x y n ^ 2 = (W.ΨSq n).eval x := by
  have h : divU W n ^ 2 = CoordinateRing.mk W (C (W.ΨSq n)) := by rw [divU, CoordinateRing.mk_ψ, CoordinateRing.mk_Ψ_sq]
  simpa only [divU, ψe, map_pow, evMk, evalEval_C] using cA (evalPt W hEq) h

lemma eΦ (W : Affine Ω) {x y : Ω} (hEq : W.Equation x y) (n : ℤ) :
    x * ψe W x y n ^ 2 - ψe W x y (n + 1) * ψe W x y (n - 1) = (W.Φ n).eval x := by
  simpa only [ψe, evMk, WeierstrassCurve.φ, evalEval_sub, evalEval_mul, evalEval_pow, evalEval_C, eval_X] using
    cA (evalPt W hEq) (CoordinateRing.mk_φ (W := W) n)

lemma eψ2 (W : Affine Ω) (x y : Ω) : ψe W x y 2 = 2 * y + W.a₁ * x + W.a₃ := by rw [ψe, W.ψ_two, ψ₂, Affine.evalEval_polynomialY]
lemma eψ3 (W : Affine Ω) (x y : Ω) : ψe W x y 3 = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := by
  rw [ψe, W.ψ_three, evalEval_C, Ψ₃]; simp

lemma nsPt [CharZero Ω] [DecidableEq Ω] (W : Affine Ω) {x y : Ω} (hns : W.Nonsingular x y) :
    ∀ n : ℕ, 1 ≤ n → (∀ i : ℕ, 1 ≤ i → i ≤ n → ψe W x y i ≠ 0) →
      ∃ (xn yn : Ω) (hnsn : W.Nonsingular xn yn),
        n • (Point.some x y hns : W.Point) = .some xn yn hnsn ∧
        xn = x - (ψe W x y ((n : ℤ) + 1) * ψe W x y ((n : ℤ) - 1)) / ψe W x y n ^ 2 ∧
        2 * yn + W.a₁ * xn + W.a₃ =
          (ψe W x y ((n : ℤ) + 2) * ψe W x y ((n : ℤ) - 1) ^ 2 - ψe W x y ((n : ℤ) - 2) * ψe W x y ((n : ℤ) + 1) ^ 2) /
          (ψe W x y 2 * ψe W x y n ^ 3) := by
  set P : W.Point := .some x y hns; let w := ψe W x y
  have hEq' : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by simpa [equation_iff] using hns.1
  have hw0 : w 0 = 0 := by simp [w, ψe]
  have hw1 : w 1 = 1 := by simp [w, ψe]
  have hw_neg (m) : w (-m) = -w m := by simp [w, ψe]
  have hw2 : w 2 = 2 * y + W.a₁ * x + W.a₃ := eψ2 W x y
  have hw3 : w 3 = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := eψ3 W x y
  have hw4 : w 4 = (2 * y + W.a₁ * x + W.a₃) * (2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 + 10 * W.b₆ * x ^ 3 +
      10 * W.b₈ * x ^ 2 + (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x + (W.b₄ * W.b₈ - W.b₆ ^ 2)) := by
    rw [show w 4 = (W.ψ 4).evalEval x y from rfl, W.ψ_four, evalEval_mul, evalEval_C, preΨ₄, ψ₂, Affine.evalEval_polynomialY]; simp; ring
  have hward : ∀ m n : ℤ, w (m + n) * w (m - n) = w (m + 1) * w (m - 1) * w n ^ 2 - w (n + 1) * w (n - 1) * w m ^ 2 := eward W hns.1
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hwn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · refine ⟨x, y, hns, one_smul ℕ P, by change x = x - (w (1 + 1) * w (1 - 1)) / w 1 ^ 2; norm_num [hw0, hw1], ?_⟩
      change 2 * y + W.a₁ * x + W.a₃ = (w (1 + 2) * w (1 - 1) ^ 2 - w (1 - 2) * w (1 + 1) ^ 2) / (w 2 * w 1 ^ 3)
      rw [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, hw0, hw_neg, hw1]
      by_cases h2z : w 2 = 0; · rw [← hw2, h2z]; simp
      · field_simp [h2z]; rw [hw2]; ring
    have hw2_ne : w 2 ≠ 0 := hwn 2 (by omega) (by omega)
    have hy_ne : y ≠ W.negY x y := fun h => hw2_ne (by rw [negY] at h; rw [hw2]; linear_combination h)
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
    · rw [two_nsmul, add_self_of_Y_ne hy_ne]
      set L := W.slope x x y y; set X2 := W.addX x x L
      have hL : L = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / w 2 := by dsimp [L]; rw [slope_of_Y_ne rfl hy_ne, negY, hw2]; congr 1; ring
      have hx2 : X2 = x - w 3 / w 2 ^ 2 := by
        simp only [X2, addX, hL]; field_simp [hw2_ne]; rw [hw3, hw2]; simp only [b₂, b₄, b₆, b₈]
        linear_combination -(W.a₁ ^ 2 + 4 * W.a₂ + 12 * x) * hEq'
      refine ⟨_, _, _, rfl, by change X2 = x - (w (2 + 1) * w (2 - 1)) / w 2 ^ 2; rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, hw1, mul_one, hx2], ?_⟩
      change 2 * W.addY x x y L + W.a₁ * X2 + W.a₃ = (w (2 + 2) * w (2 - 1) ^ 2 - w (2 - 2) * w (2 + 1) ^ 2) / (w 2 * w 2 ^ 3)
      rw [show 2 * W.addY x x y L + W.a₁ * X2 + W.a₃ = -(2 * L + W.a₁) * (X2 - x) - w 2 by simp only [addY, negY, negAddY, hw2]; ring,
        show X2 - x = -w 3 / w 2 ^ 2 by rw [hx2]; ring, hL, show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) - 2 = 0 by norm_num, hw0, hw1]
      field_simp [hw2_ne]
      have h2A : 2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) + W.a₁ * w 2 = 6 * x ^ 2 + W.b₂ * x + W.b₄ := by rw [hw2]; simp only [b₂, b₄]; ring
      have hw2sq : w 2 ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by rw [hw2]; simp only [b₂, b₄, b₆]; linear_combination 4 * hEq'
      have hbr : W.b₂ * W.b₆ - W.b₄ ^ 2 = 4 * W.b₈ := by simp only [b₂, b₄, b₆, b₈]; ring
      have hp4 : (6 * x ^ 2 + W.b₂ * x + W.b₄) * w 3 - w 2 ^ 4 =
          2 * x ^ 6 + W.b₂ * x ^ 5 + 5 * W.b₄ * x ^ 4 + 10 * W.b₆ * x ^ 3 + 10 * W.b₈ * x ^ 2 + (W.b₂ * W.b₈ - W.b₄ * W.b₆) * x + (W.b₄ * W.b₈ - W.b₆ ^ 2) := by
        rw [hw3, show w 2 ^ 4 = (w 2 ^ 2) ^ 2 by ring, hw2sq]; linear_combination x ^ 2 * hbr
      rw [hw4, ← hw2, ← hp4]; linear_combination w 2 * w 3 * h2A
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨xk, yk, hnsk, hPk, hxk, hyk⟩ := ih k (by omega) (by omega) (fun i h1 h2 => hwn i h1 (by omega))
    obtain ⟨xkm1, ykm1, hnskm1, hPkm1, hxkm1, _⟩ := ih (k - 1) (by omega) (by omega) (fun i h1 h2 => hwn i h1 (by omega))
    set K : ℤ := (k : ℤ); have hcm1 : ((k - 1 : ℕ) : ℤ) = K - 1 := by omega
    have hwk : w K ≠ 0 := hwn k (by omega) (by omega)
    have hwkp1 : w (K + 1) ≠ 0 := by simpa [w, K] using hwn (k + 1) (by omega) le_rfl
    have hwkm1 : w (K - 1) ≠ 0 := by simpa [w, hcm1] using hwn (k - 1) (by omega) (by omega)
    have hxk_ne : xk ≠ x := fun h => (div_eq_zero_iff.mp (show (w (K + 1) * w (K - 1)) / w K ^ 2 = 0 by linear_combination hxk - h)).elim
      (mul_ne_zero hwkp1 hwkm1) (pow_ne_zero 2 hwk)
    have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
    rw [add_nsmul P k 1, one_smul, hPk, add_of_X_ne hxk_ne]
    have hPkm1_eq : k • P + (-P) = (k - 1) • P := by rw [show k = (k - 1) + 1 by omega, add_nsmul, one_smul]; abel
    rw [hPk, neg_some, add_of_X_ne hxk_ne, hPkm1] at hPkm1_eq
    have hxkm1_add : W.addX xk x (W.slope xk x yk (W.negY x y)) = xkm1 := (Point.some.inj hPkm1_eq).1
    let Lp := W.slope xk x yk y; let Xk1 := W.addX xk x Lp
    have hLp : Lp = (yk - y) / (xk - x) := slope_of_X_ne hxk_ne
    have hLm : W.slope xk x yk (W.negY x y) = (yk - W.negY x y) / (xk - x) := slope_of_X_ne hxk_ne
    have hxkm1' : xkm1 = x - (w K * w (K - 2)) / w (K - 1) ^ 2 := by
      have h' : xkm1 = x - (w (((k - 1 : ℕ) : ℤ) + 1) * w (((k - 1 : ℕ) : ℤ) - 1)) / w ((k - 1 : ℕ) : ℤ) ^ 2 := hxkm1
      rwa [hcm1, show K - 1 + 1 = K by ring, show K - 1 - 1 = K - 2 by ring] at h'
    have hsubk : xk - x = -(w (K + 1) * w (K - 1)) / w K ^ 2 := by rw [hxk]; ring
    have hyk' : 2 * yk + W.a₁ * xk + W.a₃ = (w (K + 2) * w (K - 1) ^ 2 - w (K - 2) * w (K + 1) ^ 2) / (w 2 * w K ^ 3) := hyk
    have hxkp1 : Xk1 = x - (w (K + 2) * w K) / w (K + 1) ^ 2 := by
      have hdiff : Xk1 - xkm1 = -w 2 * (2 * yk + W.a₁ * xk + W.a₃) / (xk - x) ^ 2 := by
        rw [← hxkm1_add, hLm]; simp only [Xk1, addX, hLp, negY, hw2]; field_simp [hsub_ne]; ring
      rw [show Xk1 = xkm1 - w 2 * (2 * yk + W.a₁ * xk + W.a₃) / (xk - x) ^ 2 by linear_combination hdiff, hxkm1', hyk', hsubk]
      field_simp [hwk, hwkp1, hwkm1, hw2_ne]; ring
    refine ⟨_, _, _, rfl, ?_, ?_⟩
    · change Xk1 = x - (w (((k + 1 : ℕ) : ℤ) + 1) * w (((k + 1 : ℕ) : ℤ) - 1)) / w ((k + 1 : ℕ) : ℤ) ^ 2
      push_cast; rw [show K + 1 + 1 = K + 2 by ring, show K + 1 - 1 = K by ring]; exact hxkp1
    · change 2 * W.addY xk x yk Lp + W.a₁ * Xk1 + W.a₃ =
        (w (((k + 1 : ℕ) : ℤ) + 2) * w (((k + 1 : ℕ) : ℤ) - 1) ^ 2 - w (((k + 1 : ℕ) : ℤ) - 2) * w (((k + 1 : ℕ) : ℤ) + 1) ^ 2) / (w 2 * w ((k + 1 : ℕ) : ℤ) ^ 3)
      rw [show ((k + 1 : ℕ) : ℤ) = K + 1 by omega, show K + 1 + 2 = K + 3 by ring, show K + 1 - 1 = K by ring, show K + 1 - 2 = K - 1 by ring, show K + 1 + 1 = K + 2 by ring]
      have hline : 2 * W.addY xk x yk Lp + W.a₁ * Xk1 + W.a₃ = -((2 * yk + W.a₁ * xk + W.a₃ - w 2) / (xk - x) * (Xk1 - x) + w 2) := by
        simp only [Xk1, addY, negY, negAddY, hLp, hw2]; field_simp [hsub_ne]; ring
      rw [hline, hyk', hsubk, show Xk1 - x = -(w (K + 2) * w K) / w (K + 1) ^ 2 by rw [hxkp1]; ring]
      have hR1 := hward K 2; have hR2 := hward (K + 1) 2
      rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, hw1, mul_one] at hR1 hR2
      rw [show K + 1 + 2 = K + 3 by ring, show K + 1 - 2 = K - 1 by ring, show K + 1 + 1 = K + 2 by ring, show K + 1 - 1 = K by ring] at hR2
      field_simp [hwk, hwkp1, hwkm1, hw2_ne]; linear_combination w (K + 1) ^ 2 * hR1 - w K ^ 2 * hR2

lemma eqNeg (W : Affine Ω) {x y₁ y₂ : Ω} {h₁ : W.Nonsingular x y₁} {h₂ : W.Nonsingular x y₂} :
    (Point.some x y₁ h₁ : W.Point) = .some x y₂ h₂ ∨ Point.some x y₁ h₁ = -.some x y₂ h₂ :=
  Point.eq_or_eq_neg_of_xRep_eq_xRep (by simp [Point.xRep_some])

lemma fstZ [CharZero Ω] [DecidableEq Ω] (W : Affine Ω) {x y : Ω} (hns : W.Nonsingular x y)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hwk₀ : ψe W x y k₀ = 0) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ k₀ ∧ d • (Point.some x y hns : W.Point) = 0 ∧
      ψe W x y ((d : ℤ) + 1) ≠ 0 ∧ (∀ m : ℕ, ψe W x y m = 0 ↔ d ∣ m) := by
  classical
  let w := ψe W x y; have hex : ∃ k : ℕ, 1 ≤ k ∧ w k = 0 := ⟨k₀, hk₀, hwk₀⟩
  set d := Nat.find hex; have hd_spec : 1 ≤ d ∧ w d = 0 := Nat.find_spec hex; have hdle : d ≤ k₀ := Nat.find_min' hex ⟨hk₀, hwk₀⟩
  have hd2 : 2 ≤ d := by by_contra h; have h1 : d = 1 := (by omega); rw [h1] at hd_spec; simp [w, ψe] at hd_spec
  have hmin (k : ℕ) (h1 : 1 ≤ k) (h2 : k < d) : w k ≠ 0 := fun h0 => Nat.find_min hex h2 ⟨h1, h0⟩
  have hwd : w d = 0 := hd_spec.2
  refine ⟨d, hd2, hdle, ?_⟩
  let P : W.Point := .some x y hns; have hw0 : w 0 = 0 := by simp [w, ψe]
  have hw2_def : w 2 = 2 * y + W.a₁ * x + W.a₃ := eψ2 W x y
  have hward : ∀ m n : ℤ, w (m + n) * w (m - n) = w (m + 1) * w (m - 1) * w n ^ 2 - w (n + 1) * w (n - 1) * w m ^ 2 := eward W hns.1
  clear_value d
  rcases eq_or_lt_of_le hd2 with rfl | hd3
  · have h2P : (2 : ℕ) • P = 0 := by rw [two_nsmul]; exact add_self_of_Y_eq (by rw [negY]; linear_combination hw2_def.symm.trans hwd)
    have hw3_ne : w 3 ≠ 0 := by
      have hEq' : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by simpa [equation_iff] using hns.1
      have h3 : w 3 = -(W.polynomialX.evalEval x y) ^ 2 := by
        have hw2' : 2 * y + W.a₁ * x + W.a₃ = 0 := hw2_def.symm.trans hwd
        apply mul_left_cancel₀ (by norm_num : (4 : Ω) ≠ 0)
        rw [show w 3 = _ from eψ3 W x y, Affine.evalEval_polynomialX]; simp only [b₂, b₄, b₆, b₈]
        linear_combination -(48 * x + 4 * W.a₁ ^ 2 + 16 * W.a₂) * hEq' +
          ((12 * x + W.a₁ ^ 2 + 4 * W.a₂) * (2 * y + W.a₁ * x + W.a₃) +
            W.a₁ * (2 * W.a₁ * y - W.a₁ ^ 2 * x - W.a₁ * W.a₃ - 4 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄))) * hw2'
      rw [h3]; exact neg_ne_zero.mpr (pow_ne_zero 2 (hns.2.resolve_right (not_not.mpr (by rw [Affine.evalEval_polynomialY]; exact hw2_def.symm.trans hwd))))
    have hev0 {n : ℤ} (hn : Even n) : w n = 0 := by
      have hq : w n = (W.Ψ n).evalEval x y := by simpa only [w, ψe, evMk] using cA (evalPt W hns.1) (CoordinateRing.mk_ψ (W := W) n)
      rw [hq, WeierstrassCurve.Ψ, if_pos hn, evalEval_mul, ← W.ψ_two, show (W.ψ 2).evalEval x y = 0 from hwd, mul_zero]
    have hdiv : ∀ m : ℕ, w m = 0 ↔ 2 ∣ m := fun m => by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hme : Even m
        · exact ⟨fun _ => even_iff_two_dvd.mp hme, fun _ => hev0 (by obtain ⟨j, rfl⟩ := hme; exact ⟨j, by push_cast; ring⟩)⟩
        · refine ⟨fun h => absurd h ?_, fun h => absurd (even_iff_two_dvd.mpr h) hme⟩
          obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hme
          by_cases hk0 : k = 0; · subst k; simp [w, ψe]
          by_cases hk1 : k = 1; · subst k; simpa [w] using hw3_ne
          rw [show w ((2 * k + 1 : ℕ) : ℤ) = w ((k : ℤ) + 2) * w k ^ 3 - w ((k : ℤ) - 1) * w ((k : ℤ) + 1) ^ 3 by simpa [w, ψe] using cA (evalEval x y) (W.ψ_odd k)]
          have hoddN (t : ℕ) (ht : t < 2 * k + 1) (ho : ¬2 ∣ t) : w t ≠ 0 := fun hz => ho ((ih t ht).mp hz)
          by_cases hke : Even k
          · obtain ⟨j, rfl⟩ := hke
            have h0 : w ((j + j : ℕ) : ℤ) = 0 := hev0 ⟨j, by push_cast; ring⟩
            have h1 : w (((j + j : ℕ) : ℤ) - 1) ≠ 0 := by rw [show (((j + j : ℕ) : ℤ) - 1) = ((2 * j - 1 : ℕ) : ℤ) by omega]; exact hoddN _ (by omega) (by omega)
            have h2 : w (((j + j : ℕ) : ℤ) + 1) ≠ 0 := by rw [show (((j + j : ℕ) : ℤ) + 1) = ((2 * j + 1 : ℕ) : ℤ) by omega]; exact hoddN _ (by omega) (by omega)
            rw [h0, zero_pow (by norm_num), mul_zero, zero_sub]; exact neg_ne_zero.mpr (mul_ne_zero h1 (pow_ne_zero 3 h2))
          · obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hke
            have h0 : w (((2 * j + 1 : ℕ) : ℤ) + 1) = 0 := hev0 ⟨j + 1, by push_cast; ring⟩
            have h1 : w ((2 * j + 1 : ℕ) : ℤ) ≠ 0 := hoddN _ (by omega) (by omega)
            have h2 : w (((2 * j + 1 : ℕ) : ℤ) + 2) ≠ 0 := by rw [show (((2 * j + 1 : ℕ) : ℤ) + 2) = ((2 * j + 3 : ℕ) : ℤ) by omega]; exact hoddN _ (by omega) (by omega)
            rw [h0, zero_pow (by norm_num), mul_zero, sub_zero]; exact mul_ne_zero h2 (pow_ne_zero 3 h1)
    exact ⟨h2P, by simpa [w] using hw3_ne, hdiv⟩
  · obtain ⟨xdm1, ydm1, hnsdm1, hPdm1, hxdm1, hydm1⟩ := nsPt W hns (d - 1) (by omega) (fun i h1 h2 => hmin i h1 (by omega))
    set D : ℤ := (d : ℤ); have hcm1 : ((d - 1 : ℕ) : ℤ) = D - 1 := by omega
    have hxdm1_eq : xdm1 = x := by
      rw [show ((d - 1 : ℕ) : ℤ) + 1 = D by omega, show ((d - 1 : ℕ) : ℤ) - 1 = D - 2 by omega, hcm1] at hxdm1
      have h' : xdm1 = x - (w D * w (D - 2)) / w (D - 1) ^ 2 := hxdm1; rw [h', hwd]; ring
    have hPdm1_neg : (d - 1) • P = -P := by
      subst hxdm1_eq
      rcases eqNeg W (h₁ := hnsdm1) (h₂ := hns) with heq | hneg
      · exfalso
        have hdm2_0 : (d - 2) • P = 0 := add_eq_right.mp <| by
          rw [show (d - 2) • P + P = ((d - 2) + 1) • P by rw [add_nsmul, one_smul], show d - 2 + 1 = d - 1 by omega]; exact hPdm1.trans heq
        obtain ⟨_, _, h2, hP2, _, _⟩ := nsPt W hns (d - 2) (by omega) (fun i h1 h2 => hmin i h1 (by omega))
        exact Point.some_ne_zero h2 (hdm2_0 ▸ hP2).symm
      · rw [hPdm1, hneg]
    have hdP : d • P = 0 := by rw [show d = (d - 1) + 1 by omega, add_nsmul, one_smul, hPdm1_neg, neg_add_cancel]
    have hwdm1 : w (D - 1) ≠ 0 := by simpa [w, hcm1] using hmin (d - 1) (by omega) (by omega)
    have hwdp1 : w (D + 1) ≠ 0 := by
      have hydm1_neg : ydm1 = W.negY x y := by rw [hPdm1, neg_some] at hPdm1_neg; exact (Point.some.inj hPdm1_neg).2
      have hyv : 2 * ydm1 + W.a₁ * xdm1 + W.a₃ = -w 2 := by rw [hydm1_neg, hxdm1_eq, negY, hw2_def]; ring
      rw [show ((d - 1 : ℕ) : ℤ) + 2 = D + 1 by omega, show ((d - 1 : ℕ) : ℤ) - 1 = D - 2 by omega,
        show ((d - 1 : ℕ) : ℤ) - 2 = D - 3 by omega, show ((d - 1 : ℕ) : ℤ) + 1 = D by omega, hcm1] at hydm1
      have hyf : -w 2 = (w (D + 1) * w (D - 2) ^ 2 - w (D - 3) * w D ^ 2) / (w 2 * w (D - 1) ^ 3) := hyv ▸ hydm1
      have hw2_ne : w 2 ≠ 0 := hmin 2 (by omega) (by omega)
      have hpr : w (D + 1) * w (D - 2) ^ 2 = -w 2 ^ 2 * w (D - 1) ^ 3 := by
        rw [hwd] at hyf; linear_combination -((eq_div_iff (mul_ne_zero hw2_ne (pow_ne_zero 3 hwdm1))).mp hyf)
      intro h0; rw [h0, zero_mul] at hpr; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hw2_ne)) (pow_ne_zero 3 hwdm1) hpr.symm
    have hdiv : ∀ m : ℕ, w m = 0 ↔ d ∣ m := fun m => by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hmlt : m < d
        · by_cases hm0 : m = 0; · subst m; simp [hw0]
          exact ⟨fun h => absurd h (hmin m (by omega) hmlt), fun h => absurd h (Nat.not_dvd_of_pos_of_lt (by omega) hmlt)⟩
        · by_cases hdvd : d ∣ m
          · refine ⟨fun _ => hdvd, fun _ => ?_⟩; obtain ⟨q, rfl⟩ := hdvd
            have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr fun h0 => by subst h0; omega
            rcases eq_or_lt_of_le hq1 with rfl | hq2; · simpa [w] using hwd
            let a := (q - 1) * d + 1; let b := d - 1; have hr := hward a b
            have hadd : (a : ℤ) + b = ((d * q : ℕ) : ℤ) := by have : (q - 1) * d + d = d * q := (by rw [← add_one_mul, Nat.sub_add_cancel hq1, mul_comm]); dsimp [a, b]; omega
            have hsub : (a : ℤ) - b = (((q - 2) * d + 2 : ℕ) : ℤ) := by have : (q - 1) * d = (q - 2) * d + d := (by rw [← add_one_mul, show q - 2 + 1 = q - 1 by omega]); dsimp [a, b]; omega
            have hwam1 : w ((a : ℤ) - 1) = 0 := by
              rw [show (a : ℤ) - 1 = (((q - 1) * d : ℕ) : ℤ) by dsimp [a]; ring]
              exact (ih _ (by rw [mul_comm d q]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))).mpr ⟨q - 1, by ring⟩
            have hwsub : w ((a : ℤ) - b) ≠ 0 := by
              rw [hsub]; intro hz
              have hlt : (q - 2) * d + 2 < d * q := by have : (q - 2) * d + 2 * d = d * q := (by rw [← add_mul, show q - 2 + 2 = q by omega, mul_comm]); omega
              have := Nat.le_of_dvd (by norm_num) ((Nat.dvd_add_right ⟨q - 2, by ring⟩).mp ((ih _ hlt).mp hz)); omega
            rw [hadd, hwam1, show (b : ℤ) + 1 = D by dsimp [b, D]; omega, hwd] at hr
            exact (mul_eq_zero.mp (show w ((d * q : ℕ) : ℤ) * w ((a : ℤ) - b) = 0 by linear_combination hr)).resolve_right hwsub
          · refine ⟨fun hz => absurd hz ?_, fun h => absurd h hdvd⟩
            let a := m - d; have hwa : w a ≠ 0 := fun hz => (fun ⟨k, hk⟩ => hdvd ⟨k + 1, by rw [mul_add, mul_one, ← hk]; dsimp [a]; omega⟩) ((ih a (by omega)).mp hz)
            have hr := hward a D; rw [show (a : ℤ) + D = m by dsimp [a, D]; omega, hwd] at hr
            exact left_ne_zero_of_mul <| by rw [hr, zero_pow two_ne_zero, mul_zero, zero_sub, neg_ne_zero]; exact mul_ne_zero (mul_ne_zero hwdp1 hwdm1) (pow_ne_zero 2 hwa)
    exact ⟨hdP, hwdp1, hdiv⟩

lemma exists_y [IsAlgClosed Ω] (W : Affine Ω) (x : Ω) : ∃ y : Ω, W.Equation x y := by
  let q : Polynomial Ω := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hnd : q.natDegree = 2 := by dsimp [q]; compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (n := 0) (by omega)), hnd]; decide)
  exact ⟨y, by rw [equation_iff]; simp only [q, IsRoot.def, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hy; linear_combination hy⟩

lemma surjFin [CharZero Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    (W : Affine Ω) [W.IsElliptic] (p : ℕ) (hp : p.Prime) :
    Function.Surjective (fun P : W.Point => p • P) ∧ Finite {P : W.Point // p • P = 0} := by
  have htor {x y : Ω} (hns : W.Nonsingular x y) : p • (Point.some x y hns : W.Point) = 0 ↔ (W.ΨSq p).eval x = 0 := by
    rw [← esq W hns.1 p, sq_eq_zero_iff]; refine ⟨fun hpP => ?_, fun h0 => ?_⟩
    · by_contra hne
      by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ k < p ∧ ψe W x y k = 0
      · obtain ⟨k, h1, hkp, h0⟩ := hex; obtain ⟨d, hd2, hdk, hdP, _, _⟩ := fstZ W hns h1 h0
        have hcop : Nat.gcd d p = 1 := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
        have h1P : ((Nat.gcd d p : ℕ) : ℤ) • (Point.some x y hns : W.Point) = 0 := by
          rw [Nat.gcd_eq_gcd_ab, add_zsmul, mul_comm (d : ℤ), mul_comm (p : ℤ), mul_zsmul, mul_zsmul,
            show (d : ℤ) • (Point.some x y hns : W.Point) = 0 by simpa using hdP,
            show (p : ℤ) • (Point.some x y hns : W.Point) = 0 by simpa using hpP, smul_zero, smul_zero, add_zero]
        simp [hcop] at h1P
      · push Not at hex
        obtain ⟨_, _, h1, h2, _, _⟩ := nsPt W hns p hp.one_le fun i h1 h2 => (eq_or_lt_of_le h2).elim (fun h => h ▸ hne) (hex i h1)
        exact Point.some_ne_zero h1 (hpP ▸ h2).symm
    · obtain ⟨d, hd2, _, hdP, _, hdiv⟩ := fstZ W hns hp.one_le h0
      exact ((hp.eq_one_or_self_of_dvd d ((hdiv p).mp h0)).resolve_left (by omega)) ▸ hdP
  refine ⟨fun Q => ?_, ?_⟩
  · cases Q with
    | zero => exact ⟨0, nsmul_zero p⟩
    | some x₀ y₀ h₀ =>
      let f : Polynomial Ω := W.Φ p - C x₀ * W.ΨSq p
      have hdeg_lt : (C x₀ * W.ΨSq p).natDegree < (W.Φ p).natDegree :=
        (natDegree_C_mul_le _ _).trans_lt <| (by simpa using W.natDegree_ΨSq_le (p : ℤ) : _ ≤ p ^ 2 - 1).trans_lt <|
          (Nat.sub_lt (by nlinarith [hp.two_le]) zero_lt_one).trans_eq (by simp [W.natDegree_Φ])
      have hnd : f.natDegree = p ^ 2 := by rw [natDegree_sub_eq_left_of_natDegree_lt hdeg_lt]; simp [W.natDegree_Φ]
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f (by
        rw [degree_eq_natDegree (fun h => by rw [h, natDegree_zero] at hnd; nlinarith [hp.two_le]), hnd]; exact_mod_cast pow_ne_zero 2 hp.ne_zero)
      have hΦe : (W.Φ p).eval x = x₀ * (W.ΨSq p).eval x := by simp only [f, IsRoot.def, eval_sub, eval_mul, eval_C] at hx; linear_combination hx
      obtain ⟨y, hEq⟩ := exists_y W x; have hns : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEq
      let w := ψe W x y
      have hwp_ne : w p ≠ 0 := fun h0 => by
        have hΦ0 : (W.Φ p).eval x = 0 := by rw [hΦe, ← esq W hEq p, show ψe W x y p = 0 from h0, zero_pow two_ne_zero, mul_zero]
        obtain ⟨d, hd2, _, _, hdp1, hdiv⟩ := fstZ W hns hp.one_le h0
        have hdp : d = p := (hp.eq_one_or_self_of_dvd d ((hdiv p).mp h0)).resolve_left (by omega); subst hdp
        have hdm1 : w ((d : ℤ) - 1) ≠ 0 := fun hz =>
          Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((hdiv (d - 1)).mp (by simpa [w, show ((d - 1 : ℕ) : ℤ) = d - 1 by omega] using hz))
        have hΦ := eΦ W hEq d; rw [show ψe W x y d = 0 from h0, zero_pow two_ne_zero, mul_zero, zero_sub, hΦ0] at hΦ; exact mul_ne_zero hdp1 hdm1 (neg_eq_zero.mp hΦ)
      let P : W.Point := .some x y hns
      have hx0 : x - w ((p : ℤ) + 1) * w ((p : ℤ) - 1) / w p ^ 2 = x₀ := by
        have hΦ := eΦ W hEq p; rw [← esq W hEq p] at hΦe; field_simp [pow_ne_zero 2 hwp_ne]; linear_combination hΦ + hΦe
      have hpP : ∃ (yp : Ω) (hnsp : W.Nonsingular x₀ yp), p • P = .some x₀ yp hnsp := by
        by_cases hall : ∀ i : ℕ, 1 ≤ i → i ≤ p → w i ≠ 0
        · obtain ⟨xp, yp, hnsp, hPp, hxp, _⟩ := nsPt W hns p hp.one_le hall
          have : xp = x₀ := hxp.trans hx0; subst this; exact ⟨yp, hnsp, hPp⟩
        · push Not at hall; obtain ⟨i, h1, _, h0⟩ := hall; obtain ⟨d, hd2, _, hdP, _, hdiv⟩ := fstZ W hns h1 h0
          let r := p % d; let q := p / d
          have hr1 : 1 ≤ r := by have : r ≠ 0 := fun h0 => hwp_ne ((hdiv p).mpr (Nat.dvd_of_mod_eq_zero h0)); omega
          have hrl : r < d := Nat.mod_lt p (by omega)
          have hpr : p • P = r • P := by rw [← Nat.div_add_mod p d, add_nsmul, mul_nsmul, hdP, smul_zero, zero_add]
          obtain ⟨xr, yr, hnsr, hPr, hxr, _⟩ := nsPt W hns r hr1 fun i h1 h2 hz => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((hdiv i).mp hz)
          have hwr : w r ≠ 0 := fun hz => Nat.not_dvd_of_pos_of_lt (by omega) hrl ((hdiv r).mp hz)
          have hwd := eward W hEq p r
          have hsub : (p : ℤ) - r = ((d * q : ℕ) : ℤ) := by have h := Nat.div_add_mod p d; change d * q + r = p at h; omega
          rw [hsub, (hdiv (d * q)).mpr ⟨q, rfl⟩, mul_zero] at hwd
          have : xr = x₀ := by rw [hxr, ← hx0]; dsimp only [w] at hwp_ne hwr ⊢; field_simp [pow_ne_zero 2 hwp_ne, pow_ne_zero 2 hwr]; linear_combination -hwd
          subst this; exact ⟨yr, hnsr, hpr.trans hPr⟩
      obtain ⟨yp, hnsp, hPp⟩ := hpP
      exact (eqNeg W (h₁ := hnsp) (h₂ := h₀)).elim (fun h => ⟨P, by dsimp; rw [hPp, h]⟩) fun h => ⟨-P, by dsimp; rw [smul_neg, hPp, h, neg_neg]⟩
  · classical
    have hΨ_ne : W.ΨSq p ≠ 0 := W.ΨSq_ne_zero (by exact_mod_cast hp.ne_zero)
    have hImg : (Point.xRep '' {P : W.Point | p • P = 0}).Finite :=
      ((Set.finite_singleton (![1, 0] : Fin 2 → Ω)).union ((W.ΨSq p).roots.toFinset.finite_toSet.image (fun x => ![x, 1]))).subset <| by
      rintro _ ⟨P, hP, rfl⟩; cases P with
      | zero => exact .inl rfl
      | some x y h => exact .inr ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hΨ_ne).mpr ((htor h).mp hP)), Point.xRep_some h⟩
    exact Set.finite_coe_iff.mpr <| (hImg.biUnion (t := fun v => {P : W.Point | P.xRep = v}) fun v _ =>
      ({P : W.Point | P.xRep = v}).eq_empty_or_nonempty.elim (fun h => h ▸ Set.finite_empty) fun ⟨P₀, h0⟩ =>
        ((Set.finite_singleton (-P₀)).insert P₀).subset fun P hP => by
          simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using Point.eq_or_eq_neg_of_xRep_eq_xRep (hP.trans h0.symm)).subset
      fun P hP => Set.mem_biUnion ⟨P, hP, rfl⟩ rfl

end H1

namespace H2
noncomputable abbrev rA {K : Type*} [Field K] (A : VSR K) := IsLocalRing.residue A
abbrev Kv (v : H1S (NumberField.RingOfIntegers ℚ)) := Vc v
abbrev Ωv (v : H1S (NumberField.RingOfIntegers ℚ)) := CK (Kv v)
open NumberField IsDedekindDomain WeierstrassCurve Polynomial IsLocalRing IntermediateField
open WeierstrassCurve.Affine (Point equation_iff negY addX addY negAddY slope)
open WithZero (exp log exp_lt_exp exp_le_exp exp_ne_zero exp_zero exp_add exp_zsmul exp_nsmul exp_log log_one log_le_log)
open Finset (range sum_congr prod_congr univ mem_univ)
open Module (finrank finrank_pos finrank_mul_finrank)
open Fintype (card_prod card_fin)
open scoped WithZero

noncomputable abbrev sn {v : H1S (𝓞 ℚ)} (x : Ωv v) : ℝ := spectralNorm (Kv v) (Ωv v) x

section ValHelpers
variable {K : Type*} [Field K] {A : VSR K}

lemma vnat (n : ℕ) : vA A (n : K) ≤ 1 := by
  induction n with | zero => simp | succ k ih => push_cast; exact (A.valuation.map_add _ _).trans (max_le ih (by rw [map_one]))
lemma vadd_eq {x y : K} (h : vA A y < vA A x) : vA A (x + y) = vA A x :=
  (Valuation.map_add_of_distinct_val (vA A) h.ne').trans (max_eq_left h.le)
lemma vsub_eq {x y : K} (h : vA A y < vA A x) : vA A (x - y) = vA A x := by
  rw [sub_eq_add_neg]; exact vadd_eq (by rwa [vneg])
lemma v1_sub {x : K} (h : vA A x < 1) : vA A (1 - x) = 1 := (vsub_eq (by rwa [map_one])).trans (map_one _)
lemma v1_add {x : K} (h : vA A x < 1) : vA A (1 + x) = 1 := (vadd_eq (by rwa [map_one])).trans (map_one _)
lemma vadd {x y : K} {r : A.ValueGroup} (hx : vA A x ≤ r) (hy : vA A y ≤ r) : vA A (x + y) ≤ r :=
  (A.valuation.map_add _ _).trans (max_le hx hy)
lemma vsub {x y : K} {r : A.ValueGroup} (hx : vA A x ≤ r) (hy : vA A y ≤ r) : vA A (x - y) ≤ r :=
  (A.valuation.map_sub _ _).trans (max_le hx hy)
lemma vmul1 {x y : K} {r : A.ValueGroup} (hx : vA A x ≤ 1) (hy : vA A y ≤ r) : vA A (x * y) ≤ r := by
  rw [map_mul]; exact (mul_le_mul' hx hy).trans_eq (one_mul _)
lemma vlt_add {x y : K} {r : A.ValueGroup} (hx : vA A x < r) (hy : vA A y < r) : vA A (x + y) < r :=
  (A.valuation.map_add _ _).trans_lt (max_lt hx hy)
lemma vlt_sub {x y : K} {r : A.ValueGroup} (hx : vA A x < r) (hy : vA A y < r) : vA A (x - y) < r :=
  (A.valuation.map_sub _ _).trans_lt (max_lt hx hy)
lemma vlt_mul1 {x y : K} (hx : vA A x ≤ 1) (hy : vA A y < 1) : vA A (x * y) < 1 := by
  rw [map_mul]; exact ((mul_le_mul' hx le_rfl).trans_eq (one_mul _)).trans_lt hy
lemma vpow_le {a : A.ValueGroup} (ha : a ≤ 1) {m n : ℕ} (h : m ≤ n) : a ^ n ≤ a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; rw [pow_add]; exact (mul_le_mul' le_rfl (pow_le_one' ha k)).trans_eq (mul_one _)

lemma v_lt_max (z : A) : vA A (z : K) < 1 ↔ z ∈ maximalIdeal A := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  have hu : IsUnit z ↔ vA A (z : K) = 1 := ⟨fun ⟨u, hu⟩ => by
    have h1 := v_le1.mpr u.val.2; have h2 := v_le1.mpr (u⁻¹ : Aˣ).val.2
    have hm : vA A (u.val : K) * vA A ((u⁻¹ : Aˣ).val : K) = 1 := by
      rw [← map_mul, show (u.val : K) * ((u⁻¹ : Aˣ).val : K) = 1 by exact_mod_cast sval u.mul_inv, map_one]
    rw [← hu]; refine le_antisymm h1 (not_lt.mp fun hlt => lt_irrefl 1 (hm ▸ ((mul_le_mul' le_rfl h2).trans_eq (mul_one _)).trans_lt hlt)),
    fun hv => isUnit_iff_exists_inv.mpr ⟨⟨(z : K)⁻¹, v_le1.mp (by rw [map_inv₀, hv, inv_one])⟩,
      sext (mul_inv_cancel₀ fun h => zero_ne_one (by rwa [h, map_zero] at hv))⟩⟩
  rw [hu]; exact ⟨ne_of_lt, lt_of_le_of_ne (v_le1.mpr z.2)⟩
lemma v1Res {x : A} (hx : rA A x ≠ 0) : vA A (x : K) = 1 :=
  le_antisymm (v_le1.mpr x.2) (not_lt.mp fun h => hx ((residue_eq_zero_iff x).mpr ((v_lt_max x).mp h)))

end ValHelpers

section SpectralEquivalence

lemma unifKv (v : H1S (𝓞 ℚ)) : ∃ π : Kv v, Valued.v π = exp (-1 : ℤ) ∧ π ≠ 0 ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 := by
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer ℚ
  have h0 : π₀ ≠ 0 := fun h => exp_ne_zero (by rw [h, map_zero] at hπ₀; exact hπ₀.symm)
  let π : Kv v := alg ℚ (Kv v) π₀
  have hvπ : Valued.v π = exp (-1 : ℤ) := (v.valuedAdicCompletion_eq_valuation' π₀).trans hπ₀
  have hne : π ≠ 0 := (_root_.map_ne_zero _).mpr h0
  exact ⟨π, hvπ, hne, norm_pos_iff.mpr hne, Valued.toNormedField.norm_lt_one_iff.mpr (hvπ ▸ exp_lt_exp.mpr (by omega))⟩

noncomputable local instance (v : H1S (𝓞 ℚ)) : NontriviallyNormedField (Kv v) where
  non_trivial := by obtain ⟨π, _, _, hp, hl⟩ := unifKv v; exact ⟨π⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ hp).mpr hl⟩

variable {v : H1S (𝓞 ℚ)} {A : VSR (Ωv v)}

lemma sn_mul (x y : Ωv v) : sn (x * y) = sn x * sn y := (spectralMulAlgNorm (Kv v) (Ωv v)).map_mul' x y
lemma sn_pow (x : Ωv v) (n : ℕ) : sn (x ^ n) = sn x ^ n := map_pow (spectralMulAlgNorm (Kv v) (Ωv v)) x n
lemma sn_inv (x : Ωv v) : sn x⁻¹ = (sn x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp [sn, spectralNorm_zero]
  · exact eq_inv_of_mul_eq_one_right (by rw [← sn_mul, mul_inv_cancel₀ hx, sn, spectralNorm_one])
lemma sn_zpow (x : Ωv v) (k : ℤ) : sn (x ^ k) = sn x ^ k := by
  cases k with | ofNat n => simpa using sn_pow x n | negSucc n => rw [zpow_negSucc, zpow_negSucc, sn_inv, sn_pow]

lemma vLeKv (hA : GoodA v A) (y : Kv v) : vA A (alg (Kv v) (Ωv v) y) ≤ 1 ↔ Valued.v y ≤ 1 := vA_le v A hA y
lemma vLtKv (hA : GoodA v A) (y : Kv v) : vA A (alg (Kv v) (Ωv v) y) < 1 ↔ Valued.v y < 1 := vA_lt v A hA y

lemma vLeSn (hA : GoodA v A) (x : Ωv v) (hx : sn x ≤ 1) : vA A x ≤ 1 := by
  let P := minpoly (Kv v) x; have hP := minpoly.monic (isInt (R := Kv v) x)
  let Q := P.map (alg (Kv v) (Ωv v)); have hQm := hP.map (alg (Kv v) (Ωv v))
  have he : Q.eval x = 0 := by rw [eval_map]; exact minpoly.aeval (Kv v) x
  by_contra hgt; push Not at hgt
  have hs : x ^ Q.natDegree = -(∑ i ∈ range Q.natDegree, Q.coeff i * x ^ i) := by
    have hr := eval_eq_sum_range (p := Q) x; rw [Finset.sum_range_succ, hQm.coeff_natDegree, one_mul] at hr
    linear_combination he - hr
  have hlt : vA A (∑ i ∈ range Q.natDegree, Q.coeff i * x ^ i) < vA A (x ^ Q.natDegree) := by
    refine Valuation.map_sum_lt _ (by rw [map_pow]; exact (pow_pos (lt_trans (zero_lt_one' _) hgt) _).ne') fun i hi => ?_
    have hci : vA A (Q.coeff i) ≤ 1 := by
      rw [coeff_map, vLeKv hA, ← Valued.toNormedField.norm_le_one_iff]; exact (spectralValue_le_one_iff hP).mp hx i
    rw [map_mul, map_pow, map_pow]
    exact ((mul_le_mul' hci le_rfl).trans_eq (one_mul _)).trans_lt (pow_lt_pow_right₀ hgt (Finset.mem_range.mp hi))
  rw [hs, vneg] at hlt; exact lt_irrefl _ hlt

lemma vLtSn (hA : GoodA v A) (x : Ωv v) (hx : sn x < 1) : vA A x < 1 := by
  obtain ⟨π, hvπ, hπ0, hπp, _⟩ := unifKv v; obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hπp hx
  have hval := vLeSn hA ((alg (Kv v) (Ωv v) π)⁻¹ * x ^ (N + 1)) <| by
    rw [sn_mul, sn_inv, sn, spectralNorm_extends, sn_pow, inv_mul_le_iff₀ hπp, mul_one, pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg (spectralNorm_nonneg x) N) hx.le).trans hN.le
  rw [map_mul, map_inv₀, map_pow, inv_mul_le_iff₀ (v_pos ((_root_.map_ne_zero _).mpr hπ0)), mul_one] at hval
  exact not_le.mp fun hge => not_lt_of_ge (one_le_pow₀ hge)
    (hval.trans_lt ((vLtKv hA π).mpr (hvπ ▸ exp_lt_exp.mpr (by omega))))

lemma vLeSnI (hA : GoodA v A) (x : Ωv v) : vA A x ≤ 1 ↔ sn x ≤ 1 :=
  ⟨fun hAx => not_lt.mp fun hgt => by
    have hx : x ≠ 0 := fun h => by subst h; rw [sn, spectralNorm_zero] at hgt; linarith
    have hi := vLtSn hA x⁻¹ (by rw [sn_inv]; exact inv_lt_one_of_one_lt₀ hgt)
    rw [map_inv₀, inv_lt_one₀ (v_pos hx)] at hi; exact not_lt_of_ge hAx hi, vLeSn hA x⟩

lemma vLtSnI (hA : GoodA v A) (x : Ωv v) : vA A x < 1 ↔ sn x < 1 := by
  by_cases hx : x = 0; · subst hx; simp [sn, spectralNorm_zero]
  have h := vLeSnI hA x⁻¹
  rw [map_inv₀, inv_le_one₀ (v_pos hx), sn_inv, inv_le_one₀ (spectralNorm_zero_lt hx (Algebra.IsAlgebraic.isAlgebraic x))] at h
  rw [← not_le, ← not_le, h]

lemma vEqSnI (hA : GoodA v A) (x y : Ωv v) : vA A x = vA A y ↔ sn x = sn y := by
  by_cases hy : y = 0
  · subst hy; simp only [map_zero, sn, spectralNorm_zero, Valuation.zero_iff]
    exact ⟨fun h => h ▸ spectralNorm_zero, fun h => eq_zero_of_map_spectralNorm_eq_zero h (Algebra.IsAlgebraic.isAlgebraic x)⟩
  · rw [show (vA A x = vA A y) ↔ vA A (x / y) = 1 by rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hy)],
      show (sn x = sn y) ↔ sn (x / y) = 1 by rw [div_eq_mul_inv, sn_mul, sn_inv, ← div_eq_mul_inv,
        div_eq_one_iff_eq (spectralNorm_zero_lt hy (Algebra.IsAlgebraic.isAlgebraic y)).ne'],
      le_antisymm_iff, le_antisymm_iff, ← not_lt (a := vA A _), ← not_lt (a := sn _),
      vLeSnI hA, vLtSnI hA]

lemma vGal (hA : GoodA v A) (τ : Gal(Ωv v / Kv v)) (x : Ωv v) : vA A (τ x) = vA A x :=
  (vEqSnI hA _ _).mpr (spectralNorm_eq_of_equiv τ x).symm

lemma unifExt (hA : GoodA v A) (F : IF (Kv v) (Ωv v)) [FD (Kv v) F] :
    ∃ πF : F, πF ≠ 0 ∧ vA A (πF : Ωv v) < 1 ∧
      ∀ x : F, x ≠ 0 → ∃ k : ℤ, vA A (x : Ωv v) = vA A (πF : Ωv v) ^ k := by
  obtain ⟨π, hvπ, hπ0, hπp, hπl⟩ := unifKv v
  set d := finrank (Kv v) F; have hd : 0 < d := finrank_pos
  have hex : ∀ x : F, x ≠ 0 → ∃ m : ℤ, sn (x : Ωv v) ^ d = ‖π‖ ^ m := fun x hx => by
    set P := minpoly (Kv v) x; obtain ⟨q, hq⟩ := minpoly.degree_dvd (isInt x) (K := Kv v) (L := F)
    have hpow : spectralNorm (Kv v) F x ^ P.natDegree = ‖P.coeff 0‖ := by
      rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := Kv v) (L := F) x, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _), one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (minpoly.natDegree_pos (isInt x)).ne'), Real.rpow_one]
    have hv0 : Valued.v (P.coeff 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (minpoly.coeff_zero_ne_zero (isInt x) hx)
    let m0 := log (Valued.v (P.coeff 0))
    have hm0 : Valued.v (P.coeff 0) = Valued.v (π ^ (-m0)) := by rw [map_zpow₀, hvπ, ← exp_zsmul, zsmul_eq_mul, Int.cast_id, mul_neg_one, neg_neg, exp_log hv0]
    have hnc : ‖P.coeff 0‖ = ‖π‖ ^ (-m0) := by
      rw [← norm_zpow]; exact le_antisymm (Valued.toNormedField.norm_le_iff.mpr hm0.le) (Valued.toNormedField.norm_le_iff.mpr hm0.ge)
    have hspF : sn (x : Ωv v) = spectralNorm (Kv v) F x := (spectralNorm.eq_of_tower (K := Kv v) (E := F) (L := Ωv v) x).symm
    exact ⟨(-m0) * (q : ℤ), by rw [hspF, show d = P.natDegree * q from hq, pow_mul, hpow, hnc, ← zpow_natCast, ← zpow_mul]⟩
  let S : AddSubgroup ℤ :=
    { carrier := {m | ∃ x : F, x ≠ 0 ∧ sn (x : Ωv v) ^ d = ‖π‖ ^ m}
      zero_mem' := ⟨1, one_ne_zero, by simp [sn, spectralNorm_one]⟩
      add_mem' := by rintro _ _ ⟨x, hx, h1⟩ ⟨y, hy, h2⟩; exact ⟨x * y, mul_ne_zero hx hy, by
        rw [IntermediateField.coe_mul, sn_mul, mul_pow, h1, h2, zpow_add₀ hπp.ne']⟩
      neg_mem' := by rintro _ ⟨x, hx, h1⟩; exact ⟨x⁻¹, inv_ne_zero hx, by
        rw [IntermediateField.coe_inv, sn_inv, inv_pow, h1, zpow_neg]⟩ }
  obtain ⟨g₀, hg₀⟩ := Int.subgroup_cyclic S; have hg₀m : g₀ ∈ S := hg₀ ▸ AddSubgroup.subset_closure rfl
  let g : ℕ := g₀.natAbs
  have hgm : (g : ℤ) ∈ S := (Int.natAbs_eq g₀).elim (fun h => h ▸ hg₀m) (fun h => (show (g : ℤ) = -g₀ by omega) ▸ S.neg_mem hg₀m)
  have hgd : ∀ m ∈ S, (g : ℤ) ∣ m := fun m hm => by
    rw [hg₀, AddSubgroup.mem_closure_singleton] at hm; obtain ⟨k, rfl⟩ := hm; rw [zsmul_eq_mul]; exact (Int.natAbs_dvd.mpr dvd_rfl).mul_left k
  have hgp : 0 < g := by
    obtain ⟨k, hk⟩ := hgd d ⟨alg (Kv v) F π, (_root_.map_ne_zero _).mpr hπ0, by
      change sn (alg (Kv v) (Ωv v) π) ^ d = ‖π‖ ^ (d : ℤ); rw [sn, spectralNorm_extends, zpow_natCast]⟩
    by_contra h0; have : g = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at hk; omega
  obtain ⟨πF, hπF0, hπFp⟩ := hgm
  refine ⟨πF, hπF0, (vLtSnI hA _).mpr (not_le.mp fun hge => not_lt_of_ge (one_le_pow₀ hge)
    (by rw [hπFp, zpow_natCast]; exact pow_lt_one₀ hπp.le hπl hgp.ne')), fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hex x hx; obtain ⟨k, hk⟩ := hgd m ⟨x, hx, hm⟩; refine ⟨k, ?_⟩
  have heq : vA A ((x : Ωv v) ^ d) = vA A (((πF : Ωv v) ^ k) ^ d) := by
    rw [vEqSnI hA, sn_pow, sn_pow, hm, hk, zpow_mul, ← hπFp, sn_zpow,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [map_pow, map_pow, map_zpow₀] at heq
  exact (pow_left_inj₀ zero_le zero_le hd.ne').mp heq

end SpectralEquivalence

section GoodReductionAndFormalGroup

variable {K : Type*} [Field K] {A : VSR K} {W : Affine K}

abbrev IntW (A : VSR K) (W : Affine K) : Prop :=
  vA A W.a₁ ≤ 1 ∧ vA A W.a₂ ≤ 1 ∧ vA A W.a₃ ≤ 1 ∧ vA A W.a₄ ≤ 1 ∧ vA A W.a₆ ≤ 1

lemma v1_D (hW : IntW A W) {z w q c₃ c₄ c₆ : K} (hz : vA A z < 1) (hw : vA A w < 1) (hq : vA A q < 1)
    (hc₃ : vA A c₃ ≤ 1) (hc₄ : vA A c₄ ≤ 1) (hc₆ : vA A c₆ ≤ 1) :
    vA A (1 - W.a₁ * z - W.a₂ * z ^ 2 - c₃ * W.a₃ * w - c₄ * W.a₄ * z * w - c₆ * W.a₆ * q) = 1 := by
  rw [show 1 - W.a₁ * z - W.a₂ * z ^ 2 - c₃ * W.a₃ * w - c₄ * W.a₄ * z * w - c₆ * W.a₆ * q =
    1 - (W.a₁ * z + W.a₂ * z ^ 2 + c₃ * W.a₃ * w + c₄ * W.a₄ * z * w + c₆ * W.a₆ * q) by ring]
  exact v1_sub (vlt_add (vlt_add (vlt_add (vlt_add (vlt_mul1 hW.1 hz)
    (vlt_mul1 hW.2.1 (by rw [map_pow]; exact pow_lt_one₀ zero_le hz (by omega))))
    (vlt_mul1 (vmul1 hc₃ hW.2.2.1) hw))
    (vlt_mul1 (vmul1 (vmul1 hc₄ hW.2.2.2.1) hz.le) hw))
    (vlt_mul1 (vmul1 hc₆ hW.2.2.2.2) hq))

lemma vyLe1 (hW : IntW A W) {x y : K} (heq : W.Equation x y) (hx : vA A x ≤ 1) : vA A y ≤ 1 := by
  by_contra hy; push Not at hy
  have hy2 : vA A y < vA A y ^ 2 := by
    rw [sq]; exact (one_mul _).symm.trans_lt (mul_lt_mul_of_pos_right hy (lt_trans (zero_lt_one' _) hy))
  have hl : vA A (y ^ 2 + W.a₁ * x * y + W.a₃ * y) = vA A y ^ 2 := by
    rw [add_assoc, vadd_eq (by rw [map_pow]; exact vlt_add ((vmul1 (vmul1 hW.1 hx) le_rfl).trans_lt hy2) ((vmul1 hW.2.2.1 le_rfl).trans_lt hy2)), map_pow]
  have hr : vA A (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ≤ 1 :=
    vadd (vadd (vadd (by rw [map_pow]; exact pow_le_one' hx 3)
      (vmul1 hW.2.1 (by rw [map_pow]; exact pow_le_one' hx 2))) (vmul1 hW.2.2.2.1 hx)) hW.2.2.2.2
  rw [equation_iff] at heq; rw [heq] at hl; rw [hl] at hr; exact not_lt_of_ge hr (hy.trans hy2)

lemma gRedD (hW : IntW A W) (hΔ : vA A W.Δ = 1) {x y : K}
    (heq : W.Equation x y) (hx : vA A x ≤ 1) (hy : vA A y ≤ 1) :
    vA A (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) = 1 ∨ vA A (2 * y + W.a₁ * x + W.a₃) = 1 := by
  let r := rA A
  let a₁A : A := ⟨W.a₁, v_le1.mp hW.1⟩; let a₂A : A := ⟨W.a₂, v_le1.mp hW.2.1⟩; let a₃A : A := ⟨W.a₃, v_le1.mp hW.2.2.1⟩
  let a₄A : A := ⟨W.a₄, v_le1.mp hW.2.2.2.1⟩; let a₆A : A := ⟨W.a₆, v_le1.mp hW.2.2.2.2⟩
  let xA : A := ⟨x, v_le1.mp hx⟩; let yA : A := ⟨y, v_le1.mp hy⟩; let WA : Affine A := ⟨a₁A, a₂A, a₃A, a₄A, a₆A⟩
  have hΔv : (WA.Δ : K) = W.Δ := by simp only [WA, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, a₁A, a₂A, a₃A, a₄A, a₆A]; push_cast; rfl
  have hΔb : (WA.map r).Δ ≠ 0 := fun h0 => by
    rw [WeierstrassCurve.map_Δ, residue_eq_zero_iff, ← v_lt_max, hΔv, hΔ] at h0; exact lt_irrefl 1 h0
  have heqA : WA.Equation xA yA := by rw [equation_iff] at heq ⊢; exact sext (by simpa [WA, a₁A, a₂A, a₃A, a₄A, a₆A, xA, yA] using heq)
  have hns := ((WA.map r).equation_iff_nonsingular_of_Δ_ne_zero hΔb).mp <| by
    rw [equation_iff] at heqA ⊢; simpa [WeierstrassCurve.map] using cA r heqA
  rw [Affine.nonsingular_iff] at hns
  rcases hns.2 with hdX | hdY
  · left; let z : A := 3 * xA ^ 2 + 2 * a₂A * xA + a₄A - a₁A * yA
    exact (show (z : K) = _ by simp only [z, a₁A, a₂A, a₄A, xA, yA]; push_cast; rfl) ▸ v1Res (x := z) fun h0 => hdX <| by
      have h0' : 3 * r xA ^ 2 + 2 * r a₂A * r xA + r a₄A - r a₁A * r yA = 0 := by simpa only [z, map_sub, map_add, map_mul, map_pow, map_ofNat] using h0
      change r a₁A * r yA = 3 * r xA ^ 2 + 2 * r a₂A * r xA + r a₄A; linear_combination -h0'
  · right; let z : A := 2 * yA + a₁A * xA + a₃A
    exact (show (z : K) = _ by simp only [z, a₁A, a₃A, xA, yA]; push_cast; rfl) ▸ v1Res (x := z) fun h0 => hdY <| by
      have h0' : 2 * r yA + r a₁A * r xA + r a₃A = 0 := by simpa only [z, map_add, map_mul, map_ofNat] using h0
      change r yA = -r yA - r a₁A * r xA - r a₃A; linear_combination h0'

def InE1 (A : VSR K) (W : Affine K) (P : W.Point) : Prop := match P with | 0 => True | .some x _ _ => 1 < vA A x
def zp (W : Affine K) (P : W.Point) : K := match P with | 0 => 0 | .some x y _ => -x / y

lemma e1R (hW : IntW A W) {x y : K} (heq : W.Equation x y) (hx : 1 < vA A x) :
    vA A x < vA A y ∧ vA A y ^ 2 = vA A x ^ 3 ∧ y ≠ 0 ∧
      0 < vA A (-x / y) ∧ vA A (-x / y) < 1 ∧
      vA A x = (vA A (-x / y))⁻¹ ^ 2 ∧ vA A y = (vA A (-x / y))⁻¹ ^ 3 := by
  let va := vA A
  have hx0 : 0 < va x := lt_trans (zero_lt_one' _) hx
  have h13 : va x < va x ^ 3 := by simpa using pow_lt_pow_right₀ hx (by decide : 1 < 3)
  have h23 : va x ^ 2 < va x ^ 3 := pow_lt_pow_right₀ hx (by decide)
  have hrhs : va (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = va x ^ 3 := by
    have hs : va (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) < va (x ^ 3) := by
      rw [map_pow]; exact vlt_add (vlt_add ((vmul1 hW.2.1 (by rw [map_pow])).trans_lt h23)
        ((vmul1 hW.2.2.2.1 le_rfl).trans_lt h13)) (hW.2.2.2.2.trans_lt (one_lt_pow₀ hx (by decide)))
    rw [show x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ = x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) by ring, vadd_eq hs, map_pow]
  rw [equation_iff] at heq
  have hxy : va x < va y := by
    by_contra hle; push Not at hle
    have hlt : va (y ^ 2 + W.a₁ * x * y + W.a₃ * y) < va x ^ 3 :=
      vlt_add (vlt_add (by rw [map_pow]; exact (pow_le_pow_left' hle 2).trans_lt h23)
        (by rw [mul_assoc]; exact (vmul1 hW.1 (by rw [map_mul, sq]; exact mul_le_mul' le_rfl hle)).trans_lt h23))
        ((vmul1 hW.2.2.1 hle).trans_lt h13)
    rw [heq, hrhs] at hlt; exact lt_irrefl _ hlt
  have hy1 : 1 < va y := hx.trans hxy; have hy0 : 0 < va y := lt_trans (zero_lt_one' _) hy1
  have hlhs : va (y ^ 2 + W.a₁ * x * y + W.a₃ * y) = va y ^ 2 := by
    have hs : va (W.a₁ * x * y + W.a₃ * y) < va (y ^ 2) := by
      rw [map_pow, sq]; refine vlt_add ?_ ((vmul1 hW.2.2.1 le_rfl).trans_lt ((one_mul _).symm.trans_lt (mul_lt_mul_of_pos_right hy1 hy0)))
      rw [mul_assoc]; exact (vmul1 hW.1 le_rfl).trans_lt (by rw [map_mul]; exact mul_lt_mul_of_pos_right hxy hy0)
    rw [add_assoc, vadd_eq hs, map_pow]
  have hy2 : va y ^ 2 = va x ^ 3 := hlhs.symm.trans (heq ▸ hrhs)
  have hz : va (-x / y) = va x / va y := by rw [map_div₀, vneg]
  refine ⟨hxy, hy2, fun h => by subst h; rw [map_zero] at hy0; exact lt_irrefl 0 hy0,
    hz ▸ div_pos hx0 hy0, hz ▸ (div_lt_one₀ hy0).mpr hxy,
    by rw [hz, inv_div, div_pow, hy2, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hx0.ne')],
    by rw [hz, inv_div, div_pow, ← hy2, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hy0.ne')]⟩

lemma e1ZW {x y : K} (heq : W.Equation x y) (hy : y ≠ 0) :
    let z := -x / y; let w := -1 / y
    w = z ^ 3 + W.a₁ * z * w + W.a₂ * z ^ 2 * w + W.a₃ * w ^ 2 + W.a₄ * z * w ^ 2 + W.a₆ * w ^ 3 := by
  intro z w; rw [equation_iff] at heq; dsimp [z, w]; field_simp [hy]; linear_combination -heq

lemma e1N [DecidableEq K] (hW : IntW A W) {P : W.Point} (hP : InE1 A W P) :
    InE1 A W (-P) ∧ vA A (zp W (-P) + zp W P) ≤ vA A (zp W P) ^ 2 ∧
      vA A (zp W (-P)) = vA A (zp W P) := by
  cases P with
  | zero => rw [show (-Point.zero : W.Point) = .zero from neg_zero]; exact ⟨trivial, by simp [zp], rfl⟩
  | some x y h =>
    let va := vA A; obtain ⟨hxy, _, hy0, _, _, _, _⟩ := e1R hW h.1 hP; set y' := W.negY x y
    have hy'v : va y' = va y := by
      rw [show y' = -(y + (W.a₁ * x + W.a₃)) by simp [y', negY]; ring, vneg,
        vadd_eq (vlt_add ((vmul1 hW.1 le_rfl).trans_lt hxy) (hW.2.2.1.trans_lt (hP.trans hxy)))]
    have hy'0 : y' ≠ 0 := fun h0 => (lt_trans (zero_lt_one' _) (hP.trans hxy)).ne' (by rw [← hy'v, h0, map_zero])
    have hsum : zp W (-Point.some x y h) + zp W (.some x y h) = x * (W.a₁ * x + W.a₃) / (y' * y) := by
      change -x / y' + -x / y = _; field_simp [hy'0, hy0]; have hy'e : y' = -y - W.a₁ * x - W.a₃ := rfl; linear_combination -x * hy'e
    refine ⟨hP, ?_, by change va (-x / y') = va (-x / y); rw [map_div₀, map_div₀, hy'v]⟩
    rw [hsum, map_div₀, map_mul, map_mul, hy'v, ← sq]
    change _ ≤ va (-x / y) ^ 2; rw [map_div₀, vneg, div_pow, sq (va x)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (vadd (vmul1 hW.1 le_rfl) (hW.2.2.1.trans hP.le)) zero_le) zero_le

lemma e1Inj (hW : IntW A W) {P₁ P₂ : W.Point} (h₁ : InE1 A W P₁) (h₂ : InE1 A W P₂)
    (hz : zp W P₁ = zp W P₂) : P₁ = P₂ := by
  let va := vA A
  cases P₁ with
  | zero =>
    cases P₂ with
    | zero => rfl
    | some x₂ y₂ h₂' =>
      have hp := (e1R hW h₂'.1 h₂).2.2.2.1; change (0 : K) = -x₂ / y₂ at hz; rw [← hz, map_zero] at hp; exact absurd hp (lt_irrefl 0)
  | some x₁ y₁ h₁' =>
    cases P₂ with
    | zero =>
      have hp := (e1R hW h₁'.1 h₁).2.2.2.1; change -x₁ / y₁ = 0 at hz; rw [hz, map_zero] at hp; exact absurd hp (lt_irrefl 0)
    | some x₂ y₂ h₂' =>
      obtain ⟨hxy₁, _, hy₁, _, hz₁, _, _⟩ := e1R hW h₁'.1 h₁
      obtain ⟨hxy₂, _, hy₂, _, _, _, _⟩ := e1R hW h₂'.1 h₂
      set z := -x₁ / y₁; set w₁ := -1 / y₁; set w₂ := -1 / y₂
      have hw₁ := e1ZW h₁'.1 hy₁; have hw₂ := e1ZW h₂'.1 hy₂
      rw [show -x₂ / y₂ = z from hz.symm] at hw₂; change w₁ = _ at hw₁; change w₂ = _ at hw₂
      have hwlt {u : K} (hu : 1 < va u) : va (-1 / u) < 1 := by
        rw [map_div₀, vneg, map_one, one_div, inv_lt_one₀ (lt_trans (zero_lt_one' _) hu)]; exact hu
      have hw₁l := hwlt (h₁.trans hxy₁); have hw₂l := hwlt (h₂.trans hxy₂)
      have hDv := v1_D hW hz₁ (vlt_add hw₁l hw₂l)
        (vlt_add (vlt_add (by rw [map_pow]; exact pow_lt_one₀ zero_le hw₁l two_ne_zero) (vlt_mul1 hw₁l.le hw₂l))
          (by rw [map_pow]; exact pow_lt_one₀ zero_le hw₂l two_ne_zero))
        (by rw [map_one]) (by rw [map_one]) (by rw [map_one])
      simp only [one_mul] at hDv
      have hDne : 1 - W.a₁ * z - W.a₂ * z ^ 2 - W.a₃ * (w₁ + w₂) - W.a₄ * z * (w₁ + w₂) -
          W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, map_zero] at hDv)
      have hweq : w₁ = w₂ := sub_eq_zero.mp ((mul_eq_zero.mp (show (w₁ - w₂) * _ = 0 by linear_combination hw₁ - hw₂)).resolve_right hDne)
      have hyeq : y₁ = y₂ := by have h0 : -1 / y₁ = -1 / y₂ := hweq; field_simp [hy₁, hy₂] at h0; linear_combination h0
      have hxeq : x₁ = x₂ := by have h0 : -x₁ / y₁ = -x₂ / y₂ := hz; rw [hyeq] at h0; field_simp [hy₂] at h0; linear_combination -h0
      subst hxeq; subst hyeq; rfl

set_option maxHeartbeats 400000 in
lemma e1A [DecidableEq K] (hW : IntW A W) {P₁ P₂ : W.Point} (h₁ : InE1 A W P₁) (h₂ : InE1 A W P₂) :
    InE1 A W (P₁ + P₂) ∧ vA A (zp W (P₁ + P₂) - (zp W P₁ + zp W P₂)) ≤
      max (vA A (zp W P₁)) (vA A (zp W P₂)) ^ 2 := by
  cases P₁ with
  | zero => change InE1 A W (0 + P₂) ∧ vA A (zp W (0 + P₂) - (zp W 0 + zp W P₂)) ≤ _; rw [zero_add]; exact ⟨h₂, by simp [zp]⟩
  | some x₁ y₁ hP₁ =>
    cases P₂ with
    | zero => change InE1 A W (.some x₁ y₁ hP₁ + 0) ∧ vA A (zp W (.some x₁ y₁ hP₁ + 0) - (zp W (.some x₁ y₁ hP₁) + zp W 0)) ≤ _; rw [add_zero]; exact ⟨h₁, by simp [zp]⟩
    | some x₂ y₂ hP₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]; refine ⟨trivial, ?_⟩
        rw [show Point.some x₁ y₁ hP₁ = -.some x₂ y₂ hP₂ by cases hxy.1; cases hxy.2; rfl]
        change vA A (0 - _) ≤ _; rw [zero_sub, vneg]; exact (e1N hW h₂).2.1.trans (pow_le_pow_left' (le_max_right _ _) 2)
      · rw [Point.add_some hxy]; let va := vA A
        obtain ⟨_, _, hy₁, hz₁p, hz₁l, _, hy₁z⟩ := e1R hW hP₁.1 h₁
        obtain ⟨_, _, hy₂, _, hz₂l, _, hy₂z⟩ := e1R hW hP₂.1 h₂
        set z₁ := -x₁ / y₁; set z₂ := -x₂ / y₂; set w₁ := -1 / y₁; set w₂ := -1 / y₂
        set α := max (va z₁) (va z₂); have hαl : α < 1 := max_lt hz₁l hz₂l; have hα1 : α ≤ 1 := hαl.le
        have hz₁α : va z₁ ≤ α := le_max_left _ _; have hz₂α : va z₂ ≤ α := le_max_right _ _
        have hwa {x y : K} (hyz : va y = (va (-x / y))⁻¹ ^ 3) (hz : va (-x / y) ≤ α) : va (-1 / y) ≤ α ^ 3 := by
          rw [map_div₀, vneg, map_one, one_div, hyz, inv_pow, inv_inv]; exact pow_le_pow_left' hz 3
        have hw₁α : va w₁ ≤ α ^ 3 := hwa hy₁z hz₁α; have hw₂α : va w₂ ≤ α ^ 3 := hwa hy₂z hz₂α
        have hw₁0 : w₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy₁
        have hw₂0 : w₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy₂
        have hx₁z : x₁ = z₁ / w₁ := by dsimp [z₁, w₁]; field_simp [hy₁]
        have hx₂z : x₂ = z₂ / w₂ := by dsimp [z₂, w₂]; field_simp [hy₂]
        have hy₁z' : y₁ = -1 / w₁ := by dsimp [w₁]; field_simp [hy₁]
        have hy₂z' : y₂ = -1 / w₂ := by dsimp [w₂]; field_simp [hy₂]
        have hw₁e : w₁ = z₁ ^ 3 + W.a₁ * z₁ * w₁ + W.a₂ * z₁ ^ 2 * w₁ + W.a₃ * w₁ ^ 2 + W.a₄ * z₁ * w₁ ^ 2 + W.a₆ * w₁ ^ 3 := e1ZW hP₁.1 hy₁
        have hw₂e : w₂ = z₂ ^ 3 + W.a₁ * z₂ * w₂ + W.a₂ * z₂ ^ 2 * w₂ + W.a₃ * w₂ ^ 2 + W.a₄ * z₂ * w₂ ^ 2 + W.a₆ * w₂ ^ 3 := e1ZW hP₂.1 hy₂
        have h2le : va (2 : K) ≤ 1 := by exact_mod_cast vnat (A := A) 2
        have h3le : va (3 : K) ≤ 1 := by exact_mod_cast vnat (A := A) 3
        have pge {u : K} {m n : ℕ} (hu : va u ≤ α ^ n) (h : m ≤ n) : va u ≤ α ^ m := hu.trans (vpow_le hα1 h)
        have pmul {u v : K} {m n : ℕ} (hu : va u ≤ α ^ m) (hv : va v ≤ α ^ n) : va (u * v) ≤ α ^ (m + n) := by rw [map_mul, pow_add]; exact mul_le_mul' hu hv
        have ppow {u : K} {m : ℕ} (hu : va u ≤ α ^ m) (k : ℕ) : va (u ^ k) ≤ α ^ (m * k) := by rw [map_pow, pow_mul]; exact pow_le_pow_left' hu k
        have plt1 {u : K} {n : ℕ} (hu : va u ≤ α ^ n) (hn : n ≠ 0) : va u < 1 := hu.trans_lt (pow_lt_one₀ zero_le hαl hn)
        have l3 {u : K} (hu : va u ≤ α ^ 3) := plt1 hu (by decide)
        have l6 {u : K} (hu : va u ≤ α ^ 6) := plt1 hu (by decide)
        have q3 {u : K} (hu : va u ≤ α ^ 3) := pge hu (by decide : 2 ≤ 3)
        have q4 {u : K} (hu : va u ≤ α ^ 4) := pge hu (by decide : 2 ≤ 4)
        have q6 {u : K} (hu : va u ≤ α ^ 6) := pge hu (by decide : 2 ≤ 6)
        have hz₁1 : va z₁ ≤ α ^ 1 := by simpa using hz₁α
        have hz₂1 : va z₂ ≤ α ^ 1 := by simpa using hz₂α
        set ℓ := W.slope x₁ x₂ y₁ y₂; set ν := y₁ - ℓ * x₁
        have hlb : ∃ lam β : K, va lam ≤ α ^ 2 ∧ va β ≤ α ^ 3 ∧ β ≠ 0 ∧ w₁ = lam * z₁ + β ∧ w₂ = lam * z₂ + β ∧ ℓ = lam / β ∧ ν = -1 / β := by
          suffices hND : ∃ N D : K, va D = 1 ∧ va N ≤ α ^ 2 ∧
              let lam := N / D; let β := w₁ - lam * z₁; β ≠ 0 ∧ w₂ = lam * z₂ + β ∧ ℓ = lam / β by
            obtain ⟨N, D, hDv, hNl, hβ0, hw2l, hℓl⟩ := hND; set lam := N / D; set β := w₁ - lam * z₁
            have hll : va lam ≤ α ^ 2 := by rw [map_div₀, hDv, div_one]; exact hNl
            exact ⟨lam, β, hll, vsub hw₁α (pmul hll hz₁1), hβ0, by dsimp [β]; ring, hw2l, hℓl,
              by dsimp [ν]; rw [hℓl, hx₁z, hy₁z']; field_simp [hw₁0, hβ0]; dsimp [β]; ring⟩
          by_cases hx12 : x₁ = x₂
          · have hy12 : y₁ = y₂ := by
              have e1 := hP₁.1; have e2 := hP₂.1; rw [equation_iff] at e1 e2; rw [hx12] at e1
              exact (mul_eq_zero.mp (show (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) = 0 by linear_combination e1 - e2)).elim sub_eq_zero.mp
                fun h0 => absurd ⟨hx12, by change y₁ = -y₂ - W.a₁ * x₂ - W.a₃; linear_combination h0⟩ hxy
            have h2y : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := fun h0 =>
              hxy ⟨hx12, by rw [← hx12, ← hy12]; change y₁ = -y₁ - W.a₁ * x₁ - W.a₃; linear_combination h0⟩
            set N := 3 * z₁ ^ 2 + W.a₁ * w₁ + 2 * W.a₂ * z₁ * w₁ + W.a₄ * w₁ ^ 2
            set D := 1 - W.a₁ * z₁ - W.a₂ * z₁ ^ 2 - 2 * W.a₃ * w₁ - 2 * W.a₄ * z₁ * w₁ - 3 * W.a₆ * w₁ ^ 2
            have hDv : va D = 1 := v1_D hW hz₁l (l3 hw₁α) (l6 (ppow hw₁α 2)) h2le h2le h3le
            have hD0 : D ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, map_zero] at hDv)
            have hNl : va N ≤ α ^ 2 := vadd (vadd (vadd (vmul1 h3le (ppow hz₁1 2)) (q3 (vmul1 hW.1 hw₁α)))
              (q4 (pmul (vmul1 (vmul1 h2le hW.2.1) hz₁1) hw₁α))) (q6 (vmul1 hW.2.2.2.1 (ppow hw₁α 2)))
            set lam := N / D; set β := w₁ - lam * z₁
            have hβid : β * D = w₁ ^ 2 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
              rw [show β * D = w₁ * D - z₁ * N by dsimp [β, lam]; field_simp [hD0], hx₁z, hy₁z',
                show w₁ ^ 2 * (2 * (-1 / w₁) + W.a₁ * (z₁ / w₁) + W.a₃) = -2 * w₁ + W.a₁ * z₁ * w₁ + W.a₃ * w₁ ^ 2 by field_simp [hw₁0]]
              dsimp [D, N]; linear_combination 3 * hw₁e
            have hβ0 : β ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 2 hw₁0) h2y (by rw [← hβid, h0, zero_mul])
            refine ⟨N, D, hDv, hNl, hβ0, by rw [show w₂ = w₁ by dsimp [w₁, w₂]; rw [hy12], show z₂ = z₁ by dsimp [z₁, z₂]; rw [hx12, hy12]]; ring, ?_⟩
            have hℓe : ℓ = (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
              simp only [ℓ, Affine.slope, hx12, ↓reduceIte, show y₁ ≠ W.negY x₂ y₂ from fun h => hxy ⟨hx12, h⟩]; simp only [negY]; ring
            change ℓ = lam / β; rw [hℓe, show 2 * y₁ + W.a₁ * x₁ + W.a₃ = β * D / w₁ ^ 2 by rw [hβid]; field_simp [hw₁0], hx₁z, hy₁z']
            dsimp [lam, N]; field_simp [hw₁0, hD0, hβ0]; ring
          · have hz12 : z₁ ≠ z₂ := fun h0 => hx12 (Point.some.inj (e1Inj hW h₁ h₂ h0)).1
            set N := z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + W.a₁ * w₁ + W.a₂ * (z₂ + z₁) * w₁ + W.a₄ * w₁ ^ 2
            set D := 1 - W.a₁ * z₂ - W.a₂ * z₂ ^ 2 - W.a₃ * (w₁ + w₂) - W.a₄ * z₂ * (w₁ + w₂) - W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
            have hND : (w₂ - w₁) * D = (z₂ - z₁) * N := by dsimp [D, N]; linear_combination hw₂e - hw₁e
            have hDv : va D = 1 := by
              have h := v1_D hW hz₂l (l3 (vadd hw₁α hw₂α))
                (l6 (vadd (vadd (ppow hw₁α 2) (pmul hw₁α hw₂α)) (ppow hw₂α 2))) (by rw [map_one]) (by rw [map_one]) (by rw [map_one])
              simpa only [one_mul] using h
            have hD0 : D ≠ 0 := fun h0 => zero_ne_one (by rwa [h0, map_zero] at hDv)
            have hNl : va N ≤ α ^ 2 := vadd (vadd (vadd (vadd (vadd (ppow hz₂1 2) (pmul hz₂1 hz₁1)) (ppow hz₁1 2))
              (q3 (vmul1 hW.1 hw₁α))) (q4 (pmul (vmul1 hW.2.1 (vadd hz₂1 hz₁1)) hw₁α))) (q6 (vmul1 hW.2.2.2.1 (ppow hw₁α 2)))
            set lam := N / D; set β := w₁ - lam * z₁
            have hle : lam = (w₂ - w₁) / (z₂ - z₁) := by dsimp [lam]; field_simp [hD0, sub_ne_zero.mpr hz12.symm]; linear_combination -hND
            have hw1b : w₁ = lam * z₁ + β := by dsimp [β]; ring
            have hw2l : w₂ = lam * z₂ + β := by dsimp [β]; rw [hle]; field_simp [sub_ne_zero.mpr hz12.symm]; ring
            have hxd : x₁ - x₂ = β * (z₁ - z₂) / (w₁ * w₂) := by rw [hx₁z, hx₂z, div_sub_div _ _ hw₁0 hw₂0]; congr 1; linear_combination z₁ * hw2l - z₂ * hw1b
            have hβ0 : β ≠ 0 := fun h0 => sub_ne_zero.mpr hx12 (by rw [hxd, h0, zero_mul, zero_div])
            have hyd : y₁ - y₂ = lam * (z₁ - z₂) / (w₁ * w₂) := by rw [hy₁z', hy₂z', div_sub_div _ _ hw₁0 hw₂0]; congr 1; linear_combination hw1b - hw2l
            exact ⟨N, D, hDv, hNl, hβ0, hw2l, by change ℓ = lam / β; rw [show ℓ = (y₁ - y₂) / (x₁ - x₂) by simp [ℓ, hx12], hyd, hxd]; field_simp [hw₁0, hw₂0, hβ0, sub_ne_zero.mpr hz12]⟩
        obtain ⟨lam, β, hll, hβl, hβ0, hw1l, hw2l, hℓl, hνe⟩ := hlb
        set x₃ := W.addX x₁ x₂ ℓ; set γ := β ^ 2 / (w₁ * w₂)
        set c₃ : K := 1 + W.a₂ * lam + W.a₄ * lam ^ 2 + W.a₆ * lam ^ 3
        set c₂ : K := W.a₁ * lam + W.a₂ * β + W.a₃ * lam ^ 2 + 2 * W.a₄ * lam * β + 3 * W.a₆ * lam ^ 2 * β
        let L : Polynomial K := C lam * X + C β
        let Lz : Polynomial K := X ^ 3 + C W.a₁ * X * L + C W.a₂ * X ^ 2 * L + C W.a₃ * L ^ 2 + C W.a₄ * X * L ^ 2 + C W.a₆ * L ^ 3 - L
        let Rz : Polynomial K := C γ * (X - C z₁) * (X - C z₂) * (C (1 - x₃ * lam) * X - C (x₃ * β))
        have hLR_eval (z : K) (hne : lam * z + β ≠ 0) : Lz.eval z = Rz.eval z := by
          set d := lam * z + β
          have hev := cA (eval (z / d)) (W.addPolynomial_slope hP₁.1 hP₂.1 hxy)
          simp only [Affine.addPolynomial, Affine.polynomial, Affine.linePolynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_neg] at hev
          have hline : ℓ * (z / d - x₁) + y₁ = -1 / d := by rw [show ℓ * (z / d - x₁) + y₁ = ℓ * (z / d) + ν by dsimp [ν]; ring, hℓl, hνe]; field_simp [hβ0, hne]; dsimp [d]; ring
          have hx1f : z / d - x₁ = (β / w₁) * (z - z₁) / d := by rw [hx₁z]; field_simp [hne, hw₁0]; dsimp [d]; linear_combination z * hw1l
          have hx2f : z / d - x₂ = (β / w₂) * (z - z₂) / d := by rw [hx₂z]; field_simp [hne, hw₂0]; dsimp [d]; linear_combination z * hw2l
          have hx3f : z / d - x₃ = ((1 - x₃ * lam) * z - x₃ * β) / d := by field_simp [hne]; dsimp [d]; ring
          have h : (z / d) ^ 3 + W.a₂ * (z / d) ^ 2 + W.a₄ * (z / d) + W.a₆ - (-1 / d) ^ 2 - W.a₁ * (z / d) * (-1 / d) - W.a₃ * (-1 / d) =
              (β / w₁ * (z - z₁) / d) * (β / w₂ * (z - z₂) / d) * (((1 - x₃ * lam) * z - x₃ * β) / d) := by rw [← hx1f, ← hx2f, ← hx3f, ← hline]; linear_combination -hev
          simp only [Lz, Rz, L, γ, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
          exact (show _ * d ^ 3 = _ by field_simp [hne]; ring).symm.trans ((cA (· * d ^ 3) h).trans (by field_simp [hne, hw₁0, hw₂0]))
        have hLR_eq : Lz = Rz := Polynomial.eq_of_infinite_eval_eq Lz Rz <| by
          have hinj : Function.Injective (fun n : ℕ => z₁ ^ (n + 1)) := fun a b hab => by
            have := (pow_right_strictAnti₀ hz₁p hz₁l).injective (by simpa [map_pow] using cA va hab); omega
          refine ((Set.infinite_range_of_injective hinj).sdiff (Set.finite_singleton (-β / lam))).mono ?_
          rintro z ⟨_, hz⟩; exact hLR_eval z fun h0 => hz (Set.mem_singleton_iff.mpr (eq_div_of_mul_eq (fun h => hβ0 (by simpa [h] using h0)) (by linear_combination h0)))
        have hLz : Lz = C c₃ * X ^ 3 + C c₂ * X ^ 2 + C (W.a₁ * β + 2 * W.a₃ * lam * β + W.a₄ * β ^ 2 + 3 * W.a₆ * lam * β ^ 2 - lam) * X +
            C (W.a₃ * β ^ 2 + W.a₆ * β ^ 3 - β) := by dsimp [Lz, L, c₃, c₂]; simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
        have hRz : Rz = C (γ * (1 - x₃ * lam)) * X ^ 3 + C (-γ * (x₃ * β + (1 - x₃ * lam) * (z₁ + z₂))) * X ^ 2 +
            C (γ * ((1 - x₃ * lam) * (z₁ * z₂) + x₃ * β * (z₁ + z₂))) * X + C (-γ * (x₃ * β * z₁ * z₂)) := by
          dsimp [Rz]; simp only [map_add, map_sub, map_neg, map_mul, map_one]; ring
        have h3 : c₃ = γ * (1 - x₃ * lam) := by
          have hc := cA (fun P : Polynomial K => P.coeff 3) hLR_eq; rw [hLz, hRz] at hc
          simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc; norm_num at hc; exact hc
        have h2 : c₂ = -γ * (x₃ * β + (1 - x₃ * lam) * (z₁ + z₂)) := by
          have hc := cA (fun P : Polynomial K => P.coeff 2) hLR_eq; rw [hLz, hRz] at hc
          simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc; norm_num at hc; rwa [neg_mul]
        have hc3v : va c₃ = 1 := by
          rw [show c₃ = 1 + (W.a₂ * lam + W.a₄ * lam ^ 2 + W.a₆ * lam ^ 3) by ring]
          exact v1_add (plt1 (vadd (vadd (vmul1 hW.2.1 hll) (q4 (vmul1 hW.2.2.2.1 (ppow hll 2))))
            (q6 (vmul1 hW.2.2.2.2 (ppow hll 3)))) two_ne_zero)
        have hc2l : va c₂ ≤ α ^ 2 := vadd (vadd (vadd (vadd (vmul1 hW.1 hll) (q3 (vmul1 hW.2.1 hβl)))
          (q4 (vmul1 hW.2.2.1 (ppow hll 2)))) (pge (pmul (vmul1 (vmul1 h2le hW.2.2.2.1) hll) hβl) (by decide)))
          (pge (pmul (vmul1 (vmul1 h3le hW.2.2.2.2) (ppow hll 2)) hβl) (by decide))
        have h1xl : 1 - x₃ * lam ≠ 0 := fun h0 => zero_ne_one (by rw [h0, mul_zero] at h3; rwa [h3, map_zero] at hc3v)
        set y'₃ := ℓ * x₃ + ν
        have hy'₃e : y'₃ = -(1 - x₃ * lam) / β := by dsimp [y'₃]; rw [hℓl, hνe]; field_simp [hβ0]; ring
        have hy'₃0 : y'₃ ≠ 0 := hy'₃e ▸ div_ne_zero (neg_ne_zero.mpr h1xl) hβ0
        set z'₃ := -x₃ / y'₃
        have hz'₃e : z'₃ = x₃ * β / (1 - x₃ * lam) := by dsimp [z'₃]; rw [hy'₃e]; field_simp [hβ0, h1xl]
        have hz'₃s : z'₃ + (z₁ + z₂) = -(c₂ / c₃) := by rw [hz'₃e, h2, h3]; field_simp [show γ ≠ 0 from div_ne_zero (pow_ne_zero 2 hβ0) (mul_ne_zero hw₁0 hw₂0), h1xl]
        have hz'₃l : va z'₃ ≤ α := by
          rw [show z'₃ = -(c₂ / c₃) - (z₁ + z₂) by linear_combination hz'₃s]
          exact vsub (by rw [vneg, map_div₀, hc3v, div_one]; exact (pge hc2l (m := 1) (by decide)).trans_eq (pow_one α)) (vadd hz₁α hz₂α)
        have hx₃0 : x₃ ≠ 0 := fun h0 => by
          have hc := cA (eval 0) hLR_eq
          simp only [Lz, Rz, L, h0, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul, zero_add, add_zero, sub_zero] at hc
          have h1 : va (1 - (W.a₃ * β + W.a₆ * β ^ 2)) = 1 :=
            v1_sub (vlt_add (vlt_mul1 hW.2.2.1 (l3 hβl)) (vlt_mul1 hW.2.2.2.2 (l6 (ppow hβl 2))))
          exact (mul_eq_zero.mp (show β * (1 - (W.a₃ * β + W.a₆ * β ^ 2)) = 0 by linear_combination -hc)).elim hβ0 fun h => zero_ne_one (by rwa [h, map_zero] at h1)
        set w'₃ := -1 / y'₃
        have hw'₃e : w'₃ = lam * z'₃ + β := by dsimp [w'₃]; rw [hy'₃e, hz'₃e]; field_simp [hβ0, h1xl]; ring
        have hP'₃ : W.Equation x₃ y'₃ := by
          have hneg := (W.equation_neg x₃ (W.addY x₁ x₂ y₁ ℓ)).mpr (Affine.nonsingular_add hP₁ hP₂ hxy).1
          rwa [show W.negY x₃ (W.addY x₁ x₂ y₁ ℓ) = y'₃ by simp only [addY, negAddY, negY, y'₃, ν]; ring] at hneg
        have hw'₃zw := e1ZW hP'₃ hy'₃0
        have hw'₃α : va w'₃ ≤ α ^ 3 := hw'₃e ▸ vadd (pmul hll ((pow_one α).symm ▸ hz'₃l)) hβl
        have hw'₃v : va w'₃ = va z'₃ ^ 3 := by
          have hu := v1_D hW (hz'₃l.trans_lt hαl) (l3 hw'₃α) (l6 (ppow hw'₃α 2)) (by rw [map_one]) (by rw [map_one]) (by rw [map_one])
          simp only [one_mul] at hu
          have hv := cA va (show w'₃ * (1 - W.a₁ * z'₃ - W.a₂ * z'₃ ^ 2 - W.a₃ * w'₃ - W.a₄ * z'₃ * w'₃ - W.a₆ * w'₃ ^ 2) = z'₃ ^ 3 by linear_combination hw'₃zw)
          rwa [map_mul, hu, mul_one, map_pow] at hv
        have hz'₃p : 0 < va z'₃ := v_pos (div_ne_zero (neg_ne_zero.mpr hx₃0) hy'₃0)
        have hx₃gt : 1 < va x₃ := by
          rw [show x₃ = z'₃ / w'₃ by dsimp [z'₃, w'₃]; field_simp [hy'₃0], map_div₀, hw'₃v, pow_succ',
            div_mul_eq_div_div, div_self hz'₃p.ne', one_div, one_lt_inv₀ (pow_pos hz'₃p 2)]
          exact pow_lt_one₀ zero_le (hz'₃l.trans_lt hαl) two_ne_zero
        refine ⟨hx₃gt, ?_⟩
        set P₃ : W.Point := .some x₃ (W.addY x₁ x₂ y₁ ℓ) (Affine.nonsingular_add hP₁ hP₂ hxy)
        have hneg3 := e1N hW (P := P₃) hx₃gt
        have hnp3 : zp W (-P₃) = z'₃ := by change -x₃ / W.negY x₃ (W.addY x₁ x₂ y₁ ℓ) = -x₃ / y'₃; congr 1; simp only [addY, negAddY, negY, y'₃, ν]; ring
        change va (zp W P₃ - (z₁ + z₂)) ≤ α ^ 2
        rw [show zp W P₃ - (z₁ + z₂) = (zp W P₃ + z'₃) - (z'₃ + (z₁ + z₂)) by ring]
        exact vsub (by rw [← hnp3, add_comm]; exact hneg3.2.1.trans (by rw [← hneg3.2.2, hnp3]; exact pow_le_pow_left' hz'₃l 2))
          (by rw [hz'₃s, vneg, map_div₀, hc3v, div_one]; exact hc2l)

lemma e1NoT [DecidableEq K] (hW : IntW A W) {p : ℕ} (hp : p.Prime)
    (hvp : vA A (p : K) = 1) {T : W.Point} (hT : InE1 A W T) (hpT : p • T = 0) : T = 0 := by
  by_contra hT0; let va := vA A; let z := zp W
  have ⟨hzp, hzl⟩ : 0 < va (z T) ∧ va (z T) < 1 := by
    cases T with | zero => exact absurd rfl hT0 | some x y h => have r := e1R hW h.1 hT; exact ⟨r.2.2.2.1, r.2.2.2.2.1⟩
  have hnsmul : ∀ k : ℕ, 1 ≤ k → InE1 A W (k • T) ∧ va (z (k • T)) ≤ va (z T) ∧ va (z (k • T) - (k : K) * z T) < va (z T) := fun k hk => by
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0; · subst hm; rw [Nat.zero_add, one_nsmul]; exact ⟨hT, le_rfl, by simpa using hzp⟩
      · obtain ⟨hm1, hm2, hm3⟩ := ih (Nat.one_le_iff_ne_zero.mpr hm); rw [succ_nsmul]
        obtain ⟨ha, hb⟩ := e1A hW hm1 hT
        have hlt : va (z (m • T + T) - (z (m • T) + z T)) < va (z T) :=
          (hb.trans (pow_le_pow_left' (max_le hm2 le_rfl) 2)).trans_lt (by rw [sq]; exact (mul_lt_mul_of_pos_left hzl hzp).trans_eq (mul_one _))
        exact ⟨ha, by rw [show z (m • T + T) = (z (m • T + T) - (z (m • T) + z T)) + (z (m • T) + z T) by ring]; exact vadd hlt.le (vadd hm2 le_rfl),
          by rw [show z (m • T + T) - ((m + 1 : ℕ) : K) * z T = (z (m • T + T) - (z (m • T) + z T)) + (z (m • T) - (m : K) * z T) by push_cast; ring]; exact vlt_add hlt hm3⟩
  have ha := (hnsmul p hp.one_le).2.2; rw [hpT] at ha; change va (0 - (p : K) * z T) < _ at ha
  rw [zero_sub, vneg, map_mul, hvp, one_mul] at ha; exact lt_irrefl _ ha

lemma subE1 [DecidableEq K] (hW : IntW A W) (hΔ : vA A W.Δ = 1) {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx₂ : vA A x₂ ≤ 1)
    (hdx : vA A (x₁ - x₂) < 1) (hdy : vA A (y₁ - y₂) < 1) :
    InE1 A W (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) := by
  let va := vA A; have hy₂ := vyLe1 hW h₂.1 hx₂
  have hx₁ : va x₁ ≤ 1 := by rw [show x₁ = (x₁ - x₂) + x₂ by ring]; exact vadd hdx.le hx₂
  change InE1 A W (.some x₁ y₁ h₁ + .some x₂ (W.negY x₂ y₂) ((W.nonsingular_neg x₂ y₂).mpr h₂))
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ (W.negY x₂ y₂)
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]; trivial
  · rw [Point.add_some hxy]; set ℓ := W.slope x₁ x₂ y₁ (W.negY x₂ y₂)
    suffices hℓ : 1 < va ℓ by
      have hℓ2 : va ℓ < va (ℓ ^ 2) := by rw [map_pow, sq]; exact (one_mul _).symm.trans_lt (mul_lt_mul_of_pos_right hℓ (lt_trans (zero_lt_one' _) hℓ))
      have h12 := hℓ.trans hℓ2; change 1 < va (W.addX x₁ x₂ ℓ)
      rw [show W.addX x₁ x₂ ℓ = ℓ ^ 2 + (W.a₁ * ℓ - W.a₂ - x₁ - x₂) by simp [addX]; ring, vadd_eq]
      · exact h12
      · exact vlt_sub (vlt_sub (vlt_sub ((vmul1 hW.1 le_rfl).trans_lt hℓ2) (hW.2.1.trans_lt h12)) (hx₁.trans_lt h12)) (hx₂.trans_lt h12)
    set FX := 3 * x₂ ^ 2 + 2 * W.a₂ * x₂ + W.a₄ - W.a₁ * y₂; set FY := 2 * y₂ + W.a₁ * x₂ + W.a₃
    have hderiv : va FX = 1 ∨ va FY = 1 := gRedD hW hΔ h₂.1 hx₂ hy₂
    have h2le : va (2 : K) ≤ 1 := by exact_mod_cast vnat (A := A) 2
    by_cases hx12 : x₁ = x₂
    · have hy12 : y₁ ≠ y₂ := fun h => hxy ⟨hx12, by rw [Affine.negY_negY]; exact h⟩
      have hy1n : y₁ = -y₂ - W.a₁ * x₂ - W.a₃ := by
        have e1 := h₁.1; have e2 := h₂.1; rw [equation_iff] at e1 e2; rw [hx12] at e1
        linear_combination (mul_eq_zero.mp (show (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) = 0 by linear_combination e1 - e2)).resolve_left (sub_ne_zero.mpr hy12)
      have hFX : va FX = 1 := hderiv.resolve_right (ne_of_lt (by rw [show FY = -(y₁ - y₂) by dsimp [FY]; linear_combination hy1n, vneg]; exact hdy))
      have hℓe : ℓ = (FX - W.a₁ * (y₁ - y₂)) / (y₁ - y₂) := by
        simp only [ℓ, Affine.slope, hx12, ↓reduceIte, show y₁ ≠ W.negY x₂ (W.negY x₂ y₂) from fun h => hxy ⟨hx12, h⟩]
        rw [show y₁ - W.negY x₂ y₁ = y₁ - y₂ by simp only [negY]; linear_combination hy1n]; congr 1; dsimp [FX]; ring
      rw [hℓe, map_div₀, vsub_eq (hFX.symm ▸ vlt_mul1 hW.1 hdy), hFX, one_div, one_lt_inv₀ (v_pos (sub_ne_zero.mpr hy12))]; exact hdy
    · have hℓe : ℓ = (y₁ - W.negY x₂ y₂) / (x₁ - x₂) := by simp [ℓ, hx12]
      by_cases hFY : va FY < 1
      · have hFX := hderiv.resolve_right hFY.ne
        set U := x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂
        have hsub : (y₁ - y₂) * (y₁ + y₂ + W.a₁ * x₁ + W.a₃) = (x₁ - x₂) * U := by
          have e1 := h₁.1; have e2 := h₂.1; rw [equation_iff] at e1 e2; dsimp [U]; linear_combination e1 - e2
        have hUv : va U = 1 := by
          rw [show U = FX + (x₁ - x₂) * (x₁ + 2 * x₂ + W.a₂) by dsimp [U, FX]; ring,
            vadd_eq (hFX.symm ▸ by rw [mul_comm]; exact vlt_mul1 (vadd (vadd hx₁ (vmul1 h2le hx₂)) hW.2.1) hdx), hFX]
        have hy12 : y₁ - y₂ ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hsub; exact mul_ne_zero (sub_ne_zero.mpr hx12) (fun hu => zero_ne_one (by rwa [hu, map_zero] at hUv)) hsub.symm
        have hℓa : ℓ = (U - W.a₁ * (y₁ - y₂)) / (y₁ - y₂) := by
          rw [hℓe]; field_simp [sub_ne_zero.mpr hx12, hy12]
          rw [show y₁ - W.negY x₂ y₂ = (y₁ + y₂ + W.a₁ * x₁ + W.a₃) - W.a₁ * (x₁ - x₂) by simp [negY]; ring]; linear_combination hsub
        rw [hℓa, map_div₀, vsub_eq (hUv.symm ▸ vlt_mul1 hW.1 hdy), hUv, one_div, one_lt_inv₀ (v_pos hy12)]; exact hdy
      · have hFY1 : va FY = 1 := le_antisymm (vadd (vadd (vmul1 h2le hy₂) (vmul1 hW.1 hx₂)) hW.2.2.1) (not_lt.mp hFY)
        rw [hℓe, map_div₀, show y₁ - W.negY x₂ y₂ = FY + (y₁ - y₂) by simp [FY, negY]; ring,
          vadd_eq (hFY1.symm ▸ hdy), hFY1, one_div, one_lt_inv₀ (v_pos (sub_ne_zero.mpr hx12))]; exact hdx

end GoodReductionAndFormalGroup

section ResidueAndRamification

variable {v : H1S (𝓞 ℚ)} {A : VSR (Ωv v)}

noncomputable abbrev Bs (v : H1S (𝓞 ℚ)) : Subfield (Ωv v) := (⊥ : IF (Kv v) (Ωv v)).toSubfield
lemma cZ_Kv (v : H1S (𝓞 ℚ)) : CharZero (Kv v) := charZero_of_injective_algebraMap (alg ℚ (Kv v)).injective
local instance (v : H1S (𝓞 ℚ)) : Normal (Kv v) (Ωv v) := ⟨fun _ => IsAlgClosed.splits _⟩

lemma galI (F : IF (Kv v) (Ωv v)) : IsGalois F (Ωv v) := by
  have := cZ_Kv v; have : CharZero F := charZero_of_injective_algebraMap (alg (Kv v) F).injective
  have : Algebra.IsAlgebraic F (Ωv v) := Algebra.IsAlgebraic.tower_top (K := Kv v) F
  have : Normal F (Ωv v) := Normal.tower_top_of_normal (Kv v) F (Ωv v)
  have : Algebra.IsSeparable F (Ωv v) := Algebra.IsAlgebraic.isSeparable_of_perfectField; exact IsGalois.mk

lemma fdR (F : IF (Kv v) (Ωv v)) [FD (Kv v) F] (M : IF F (Ωv v)) [FD F M] : FD (Kv v) (M.restrictScalars (Kv v)) := by
  let _ : Algebra (Kv v) M := ((alg F M).comp (alg (Kv v) F)).toAlgebra
  have : IsScalarTower (Kv v) F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FD (Kv v) M := Module.Finite.trans F M
  exact (LinearEquiv.mk ⟨⟨fun x : M => (⟨x.1, x.2⟩ : M.restrictScalars (Kv v)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    (fun x => ⟨x.1, x.2⟩) (fun _ => rfl) (fun _ => rfl)).finiteDimensional

def kF (A : VSR (Ωv v)) (E : Subfield (Ωv v)) : Subfield (ResidueField A) where
  carrier := {r | ∃ x : A, (x : Ωv v) ∈ E ∧ rA A x = r}
  mul_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, E.mul_mem hx hy, map_mul _ x y⟩
  one_mem' := ⟨1, E.one_mem, map_one _⟩
  add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, E.add_mem hx hy, map_add _ x y⟩
  zero_mem' := ⟨0, E.zero_mem, map_zero _⟩
  neg_mem' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, E.neg_mem hx, map_neg _ x⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hr : rA A x = 0; · rw [hr, inv_zero]; exact ⟨0, E.zero_mem, map_zero _⟩
    have hxv := v1Res hr
    refine ⟨⟨(x : Ωv v)⁻¹, v_le1.mp (by rw [map_inv₀, hxv, inv_one])⟩, E.inv_mem hx, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← map_mul]; exact (cA (rA A) (sext (inv_mul_cancel₀ fun h => zero_ne_one (by rwa [h, map_zero] at hxv)))).trans (map_one _)

lemma kF_mono {E₁ E₂ : Subfield (Ωv v)} (h : E₁ ≤ E₂) : kF A E₁ ≤ kF A E₂ := by rintro r ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩
lemma FM_le (F : IF (Kv v) (Ωv v)) (M : IF F (Ωv v)) : F.toSubfield ≤ M.toSubfield := fun x hx => M.algebraMap_mem ⟨x, hx⟩
noncomputable abbrev kFAlg {E₁ E₂ : Subfield (Ωv v)} (h : E₁ ≤ E₂) : Algebra (kF A E₁) (kF A E₂) :=
  (Subfield.inclusion (kF_mono (A := A) h)).toAlgebra
abbrev ResEquiv (A : VSR (Ωv v)) {E₁ E₂ : Subfield (Ωv v)} (h : E₁ ≤ E₂) :=
  @AlgEquiv (kF A E₁) (kF A E₂) (kF A E₂) _ _ _ (kFAlg (A := A) h) (kFAlg (A := A) h)
lemma resLt (x y : A) : rA A x = rA A y ↔ vA A ((x : Ωv v) - (y : Ωv v)) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← v_lt_max]; rfl

lemma finKb (hA : GoodA v A) : Finite (kF A (Bs v)) := by
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : v.asIdeal.IsMaximal := v.isMaximal; let _ : Field (𝓞 ℚ ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let eQ := alg ℚ (Kv v); let eK := alg (Kv v) (Ωv v)
  have hqval (q : ℚ) : Valued.v (eQ q) = v.valuation ℚ q := v.valuedAdicCompletion_eq_valuation' q
  have hvo (a : 𝓞 ℚ) : v.valuation ℚ (a : ℚ) = v.intValuation a := v.valuation_of_algebraMap a
  have hle (a : 𝓞 ℚ) : v.valuation ℚ (a : ℚ) ≤ 1 := hvo a ▸ v.intValuation_le_one a
  have hlt (a : 𝓞 ℚ) : v.valuation ℚ (a : ℚ) < 1 ↔ a ∈ v.asIdeal := hvo a ▸ v.intValuation_lt_one_iff_mem a
  have hmemA (a : 𝓞 ℚ) : eK (eQ (a : ℚ)) ∈ A := by rw [← v_le1, vLeKv hA, hqval]; exact hle a
  let φ : 𝓞 ℚ →+* ResidueField A := (rA A).comp ((eK.comp (eQ.comp (alg (𝓞 ℚ) ℚ))).codRestrict A.toSubring hmemA)
  let ψ := Ideal.Quotient.lift v.asIdeal φ fun a ha => by
    change rA A ⟨_, hmemA a⟩ = 0; rw [residue_eq_zero_iff, ← v_lt_max]
    change vA A (eK (eQ (a : ℚ))) < 1; rw [vLtKv hA, hqval]; exact (hlt a).mpr ha
  have hsurj : ∀ r : kF A (Bs v), ∃ q, ψ q = r.1 := by
    rintro ⟨_, ⟨xA, hxbot, rfl⟩⟩; obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hxbot
    have hx_le : Valued.v x ≤ 1 := (vLeKv hA x).mp (hx ▸ v_le1.mpr xA.2)
    obtain ⟨_, hdiff', q, rfl⟩ := mem_closure_iff_nhds.mp (v.denseRange_algebraMap ℚ x) {y | Valued.v (y - x) < 1}
      (Valued.mem_nhds.mpr ⟨1, fun y hy => by simpa using hy⟩)
    have hdiff : Valued.v (eQ q - x) < 1 := hdiff'
    have hq_le : v.valuation ℚ q ≤ 1 := by
      rw [← hqval, show eQ q = (eQ q - x) + x by ring]; exact (Valuation.map_add _ _ _).trans (max_le hdiff.le hx_le)
    let nO : 𝓞 ℚ := alg ℤ (𝓞 ℚ) q.num; let dO : 𝓞 ℚ := alg ℤ (𝓞 ℚ) (q.den : ℤ)
    have hqeq : q = (nO : ℚ) / (dO : ℚ) := by simp [nO, dO, Rat.num_div_den]
    have hd0 : (dO : ℚ) ≠ 0 := by simp [dO, q.den_nz]
    have hd_nm : dO ∉ v.asIdeal := fun hdm => by
      have hn_m : nO ∈ v.asIdeal := (hlt nO).mp <| by
        rw [show (nO : ℚ) = q * (dO : ℚ) by rw [hqeq, div_mul_cancel₀ _ hd0], map_mul]
        exact ((mul_le_mul_of_nonneg_right hq_le zero_le).trans_eq (one_mul _)).trans_lt ((hlt dO).mpr hdm)
      obtain ⟨u, w, huw⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr q.reduced : IsCoprime q.num (q.den : ℤ))
      have h1 : (1 : 𝓞 ℚ) = alg ℤ (𝓞 ℚ) u * nO + alg ℤ (𝓞 ℚ) w * dO := by dsimp [nO, dO]; exact_mod_cast huw.symm
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (h1 ▸ add_mem (Ideal.mul_mem_left _ _ hn_m) (Ideal.mul_mem_left _ _ hdm)))
    have hdv : v.valuation ℚ (dO : ℚ) = 1 := le_antisymm (hle dO) (not_lt.mp (fun h => hd_nm ((hlt dO).mp h)))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal dO)⁻¹
    have hdb : dO * b - 1 ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hb, mul_inv_cancel₀ (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]), sub_self]
    refine ⟨Ideal.Quotient.mk v.asIdeal (nO * b), ?_⟩
    change rA A ⟨_, hmemA _⟩ = rA A xA; rw [resLt]
    change vA A (eK (eQ ((nO * b : 𝓞 ℚ) : ℚ)) - (xA : Ωv v)) < 1
    rw [← hx, ← map_sub, vLtKv hA, show eQ ((nO * b : 𝓞 ℚ) : ℚ) - x = eQ (((nO * b : 𝓞 ℚ) : ℚ) - q) + (eQ q - x) by rw [map_sub]; ring]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hdiff)
    rw [hqval, show ((nO * b : 𝓞 ℚ) : ℚ) - q = (nO : ℚ) * ((dO * b - 1 : 𝓞 ℚ) : ℚ) / (dO : ℚ) by rw [hqeq]; push_cast; field_simp [hd0], map_div₀, map_mul, hdv, div_one]
    exact ((mul_le_mul_of_nonneg_right (hle nO) zero_le).trans_eq (one_mul _)).trans_lt ((hlt _).mpr hdb)
  exact Finite.of_injective (fun r => (hsurj r).choose) fun r₁ r₂ h => sext ((hsurj r₁).choose_spec.symm.trans ((cA ψ h).trans (hsurj r₂).choose_spec))

lemma liRam {E₁ E₂ : Subfield (Ωv v)} (hE : E₁ ≤ E₂) {p : ℕ} {ϖ : Ωv v} (hϖE : ϖ ∈ E₂) (hϖ0 : ϖ ≠ 0)
    (hϖv : ∀ (i j : Fin p) (a b : E₁), a ≠ 0 → b ≠ 0 → vA A (a : Ωv v) * vA A ϖ ^ i.1 = vA A (b : Ωv v) * vA A ϖ ^ j.1 → i = j)
    {ι : Type*} [Fintype ι] (u : ι → A) (huE : ∀ j, (u j : Ωv v) ∈ E₂)
    (hu_ind : @LinearIndependent ι (kF A E₁) (kF A E₂) (fun j => ⟨rA A (u j), ⟨u j, huE j, rfl⟩⟩) _ _ (kFAlg (A := A) hE).toModule) :
    @LinearIndependent (Fin p × ι) E₁ E₂
      (fun x => ⟨ϖ ^ x.1.1 * (u x.2 : Ωv v), E₂.mul_mem (E₂.pow_mem hϖE _) (huE x.2)⟩) _ _ (Subfield.inclusion hE).toAlgebra.toModule := by
  let _ : Algebra (kF A E₁) (kF A E₂) := kFAlg hE; let _ : Algebra E₁ E₂ := (Subfield.inclusion hE).toAlgebra
  classical
  let va := vA A; let r := rA A
  rw [Fintype.linearIndependent_iff]; intro c hc
  set T : Fin p → Ωv v := fun i => ∑ j : ι, (c (i, j) : Ωv v) * (u j : Ωv v)
  have hsumT : ∑ i : Fin p, T i * ϖ ^ i.1 = 0 := by
    have hcv := cA (fun y : E₂ => (y : Ωv v)) hc; rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, Fintype.sum_prod_type] at hcv
    rw [← hcv]; exact sum_congr rfl fun i _ => by
      rw [Finset.sum_mul]; exact sum_congr rfl fun j _ => by
        change (c (i, j) : Ωv v) * (u j : Ωv v) * ϖ ^ i.1 = (c (i, j) : Ωv v) * (ϖ ^ i.1 * (u j : Ωv v)); ring
  have hTv : ∀ i : Fin p, (∃ j, c (i, j) ≠ 0) → ∃ a : E₁, a ≠ 0 ∧ va (T i) = va (a : Ωv v) := fun i ⟨j₀, hj₀⟩ => by
    obtain ⟨jm, _, hjm⟩ := Finset.exists_max_image univ (fun j : ι => va (c (i, j) : Ωv v)) ⟨j₀, mem_univ _⟩
    let a : E₁ := c (i, jm)
    have hap : 0 < va (a : Ωv v) := (v_pos (by exact_mod_cast hj₀)).trans_le (hjm j₀ (mem_univ _))
    have ha0 : (a : Ωv v) ≠ 0 := fun h => by rw [h, map_zero] at hap; exact lt_irrefl 0 hap
    let bA (j : ι) : A := ⟨((c (i, j) / a : E₁) : Ωv v), v_le1.mp (by change va ((c (i, j) : Ωv v) / (a : Ωv v)) ≤ 1; rw [map_div₀, div_le_one₀ hap]; exact hjm j (mem_univ _))⟩
    let wA : A := ∑ j, bA j * u j
    have hw_ne : r wA ≠ 0 := fun h0 => by
      let cb (j : ι) : kF A E₁ := ⟨r (bA j), ⟨bA j, (c (i, j) / a).2, rfl⟩⟩
      have hlin : ∑ j : ι, cb j • (⟨r (u j), ⟨u j, huE j, rfl⟩⟩ : kF A E₂) = 0 := by
        apply sext; rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← h0]
        change ∑ j, r (bA j) * r (u j) = r (∑ j, bA j * u j); rw [map_sum]; exact sum_congr rfl fun j _ => (map_mul r _ _).symm
      exact one_ne_zero ((show cb jm = 1 from sext (by change r (bA jm) = 1; rw [show bA jm = 1 from sext (div_self ha0), map_one])) ▸ Fintype.linearIndependent_iff.mp hu_ind cb hlin jm)
    refine ⟨a, fun h => ha0 (sval h), ?_⟩
    have hTi : T i = (a : Ωv v) * (wA : Ωv v) := by
      have : (wA : Ωv v) = T i / (a : Ωv v) := by dsimp [wA, bA, T]; rw [Finset.sum_div]; push_cast; exact sum_congr rfl fun j _ => by change ((c (i, j) : Ωv v) / (a : Ωv v)) * _ = _; ring
      rw [this, mul_div_cancel₀ _ ha0]
    rw [hTi, map_mul, v1Res hw_ne, mul_one]
  by_contra hnot; push Not at hnot; obtain ⟨⟨i₀, j₀⟩, hc₀⟩ := hnot
  let S := univ.filter fun i : Fin p => ∃ j : ι, c (i, j) ≠ 0
  have hsumS : ∑ i ∈ S, T i * ϖ ^ i.1 = 0 := by
    rw [← hsumT]; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    dsimp only [T]; rw [Finset.sum_eq_zero fun j _ => by
      have h0 : c (i, j) = 0 := by by_contra hne; exact hi (Finset.mem_filter.mpr ⟨mem_univ _, ⟨j, hne⟩⟩)
      rw [show (c (i, j) : Ωv v) = 0 from sval h0, zero_mul], zero_mul]
  obtain ⟨im, him, hge⟩ := Finset.exists_max_image S (fun i : Fin p => va (T i * ϖ ^ i.1)) ⟨i₀, Finset.mem_filter.mpr ⟨mem_univ _, ⟨j₀, hc₀⟩⟩⟩
  obtain ⟨am, ham0, hamv⟩ := hTv im (Finset.mem_filter.mp him).2
  have hmp : 0 < va (T im * ϖ ^ im.1) := by rw [map_mul, map_pow, hamv]; exact mul_pos (v_pos (by exact_mod_cast ham0)) (pow_pos (v_pos hϖ0) _)
  have her : va (∑ i ∈ S.erase im, T i * ϖ ^ i.1) < va (T im * ϖ ^ im.1) :=
    Valuation.map_sum_lt _ hmp.ne' fun i hi => by
      obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi; obtain ⟨ai, hai0, haiv⟩ := hTv i (Finset.mem_filter.mp hiS).2
      exact lt_of_le_of_ne (hge i hiS) fun heq => hne (by rw [map_mul, map_mul, map_pow, map_pow, haiv, hamv] at heq; exact hϖv i im ai am hai0 ham0 heq)
  have hv := vadd_eq her; rw [Finset.add_sum_erase S (fun i => T i * ϖ ^ i.1) him, hsumS, map_zero] at hv; exact hmp.ne' hv.symm

lemma finKf (hA : GoodA v A) (M : IF (Kv v) (Ωv v)) [FD (Kv v) M] : Finite (kF A M.toSubfield) := by
  let Ms := M.toSubfield; let k0 := kF A (Bs v); let kM := kF A Ms
  have hbotM : Bs v ≤ Ms := fun _ h => (bot_le : ⊥ ≤ M) h
  let _ : Algebra k0 kM := kFAlg hbotM; let _ : Algebra (Bs v) Ms := (Subfield.inclusion hbotM).toAlgebra
  have : Finite k0 := finKb hA
  have hfr : finrank (Bs v) Ms = finrank (Kv v) M :=
    (Algebra.finrank_eq_of_equiv_equiv (botEquiv (Kv v) (Ωv v)).symm.toRingEquiv
      { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl } (RingHom.ext fun _ => sext rfl)).symm
  have : FD (Bs v) Ms := Module.finite_of_finrank_pos (hfr.symm ▸ finrank_pos)
  have : FD k0 kM := by
    let B := Module.Basis.ofVectorSpace k0 kM
    suffices hfin : Finite (Module.Basis.ofVectorSpaceIndex k0 kM) by let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex k0 kM); exact Module.Finite.of_basis B
    by_contra hinf; rw [not_finite_iff_infinite] at hinf; set d := finrank (Kv v) M
    let emb := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex k0 kM); let f : Fin (d + 1) → _ := fun j => emb j.1
    have hind : LinearIndependent k0 (fun j => B (f j)) := B.linearIndependent.comp f (fun _ _ h => Fin.ext (emb.injective h))
    let u (j : Fin (d + 1)) : A := Exists.choose (B (f j)).2; have huE (j) : (u j : Ωv v) ∈ Ms := (Exists.choose_spec (B (f j)).2).1
    rw [show (fun j => B (f j)) = fun j => ⟨rA A (u j), ⟨u j, huE j, rfl⟩⟩ from funext fun j => sext (Exists.choose_spec (B (f j)).2).2.symm] at hind
    have hcard := (liRam (A := A) hbotM (p := 1) (ϖ := 1) Ms.one_mem one_ne_zero (fun i j _ _ _ _ _ => Subsingleton.elim i j) u huE hind).fintype_card_le_finrank
    rw [card_prod, card_fin, card_fin, one_mul, hfr] at hcard; omega
  exact Module.finite_of_finite k0

lemma galV (hA : GoodA v A) {F : IF (Kv v) (Ωv v)} {M : IF F (Ωv v)} (σ : M ≃ₐ[F] M) (x : M) :
    vA A ((σ x : M) : Ωv v) = vA A (x : Ωv v) := by
  have : Normal F (Ωv v) := Normal.tower_top_of_normal (Kv v) F (Ωv v)
  have h1 : ((σ.liftNormal (Ωv v)).restrictScalars (Kv v)) (x : Ωv v) = ((σ x : M) : Ωv v) := AlgEquiv.liftNormal_commutes σ (Ωv v) x
  rw [← h1]; exact vGal hA _ x.1

lemma galA (hA : GoodA v A) {F : IF (Kv v) (Ωv v)} {M : IF F (Ωv v)} (σ : M ≃ₐ[F] M) (x : A) (hx : (x : Ωv v) ∈ M) :
    ((σ ⟨x.1, hx⟩ : M) : Ωv v) ∈ A := v_le1.mp ((galV hA σ ⟨x.1, hx⟩).trans_le (v_le1.mpr x.2))

lemma rAutW (hA : GoodA v A) {F : IF (Kv v) (Ωv v)} {M : IF F (Ωv v)} (σ : M ≃ₐ[F] M)
    (x y : A) (hx : (x : Ωv v) ∈ M) (hy : (y : Ωv v) ∈ M) (hxy : rA A x = rA A y) :
    rA A ⟨_, galA hA σ x hx⟩ = rA A ⟨_, galA hA σ y hy⟩ := by
  rw [resLt] at hxy ⊢
  have hs : ((σ ⟨x.1, hx⟩ : M) : Ωv v) - ((σ ⟨y.1, hy⟩ : M) : Ωv v) = ((σ (⟨x.1, hx⟩ - ⟨y.1, hy⟩) : M) : Ωv v) := by rw [map_sub]; rfl
  change vA A (((σ ⟨x.1, hx⟩ : M) : Ωv v) - ((σ ⟨y.1, hy⟩ : M) : Ωv v)) < 1; rwa [hs, galV hA σ]

noncomputable def resAut (hA : GoodA v A) (F : IF (Kv v) (Ωv v)) (M : IF F (Ωv v)) : (M ≃ₐ[F] M) →* ResEquiv A (FM_le F M) := by
  let kM := kF A M.toSubfield; let r := rA A; let _ : Algebra (kF A F.toSubfield) kM := kFAlg (FM_le F M)
  let fn (σ : M ≃ₐ[F] M) (z : kM) : kM :=
    ⟨r ⟨_, galA hA σ (Exists.choose z.2) (Exists.choose_spec z.2).1⟩, ⟨⟨_, galA hA σ (Exists.choose z.2) (Exists.choose_spec z.2).1⟩, (σ ⟨_, (Exists.choose_spec z.2).1⟩).2, rfl⟩⟩
  have hfn (σ : M ≃ₐ[F] M) (x : A) (hx : (x : Ωv v) ∈ M) :
      fn σ ⟨r x, ⟨x, hx, rfl⟩⟩ = ⟨r ⟨_, galA hA σ x hx⟩, ⟨_, (σ ⟨x.1, hx⟩).2, rfl⟩⟩ :=
    sext (rAutW hA σ _ x _ hx (Exists.choose_spec (⟨x, hx, rfl⟩ : _ ∈ kM)).2)
  refine
    { toFun := fun σ =>
        { toFun := fn σ, invFun := fn σ.symm
          left_inv := fun ⟨_, ⟨x, hx, rfl⟩⟩ => by rw [hfn σ x hx, hfn σ.symm _ (σ ⟨x.1, hx⟩).2]; exact sext (by simp [r])
          right_inv := fun ⟨_, ⟨x, hx, rfl⟩⟩ => by rw [hfn σ.symm x hx, hfn σ _ (σ.symm ⟨x.1, hx⟩).2]; exact sext (by simp [r])
          map_mul' := fun ⟨_, ⟨x, hx, rfl⟩⟩ ⟨_, ⟨y, hy, rfl⟩⟩ => by
            rw [show (⟨r x, ⟨x, hx, rfl⟩⟩ : kM) * ⟨_, ⟨y, hy, rfl⟩⟩ = ⟨r (x * y), ⟨x * y, M.mul_mem hx hy, rfl⟩⟩ from sext (map_mul _ x y).symm,
              hfn σ (x * y), hfn σ x hx, hfn σ y hy]; apply sext; change r _ = r _ * r _
            rw [← map_mul]; exact cA _ (sext (by change ((σ (⟨x.1, hx⟩ * ⟨y.1, hy⟩) : M) : Ωv v) = _; rw [map_mul]; rfl))
          map_add' := fun ⟨_, ⟨x, hx, rfl⟩⟩ ⟨_, ⟨y, hy, rfl⟩⟩ => by
            rw [show (⟨r x, ⟨x, hx, rfl⟩⟩ : kM) + ⟨_, ⟨y, hy, rfl⟩⟩ = ⟨r (x + y), ⟨x + y, M.add_mem hx hy, rfl⟩⟩ from sext (map_add _ x y).symm,
              hfn σ (x + y), hfn σ x hx, hfn σ y hy]; apply sext; change r _ = r _ + r _
            rw [← map_add]; exact cA _ (sext (by change ((σ (⟨x.1, hx⟩ + ⟨y.1, hy⟩) : M) : Ωv v) = _; rw [map_add]; rfl))
          commutes' := fun ⟨_, ⟨x, hxF, rfl⟩⟩ => by
            change fn σ ⟨r x, ⟨x, FM_le F M hxF, rfl⟩⟩ = _; rw [hfn σ x (FM_le F M hxF)]; apply sext
            change r ⟨((σ (alg F M ⟨x.1, hxF⟩) : M) : Ωv v), _⟩ = r x
            exact cA _ (sext (by change ((σ (alg F M ⟨x.1, hxF⟩) : M) : Ωv v) = _; rw [AlgEquiv.commutes]; rfl)) }
      map_one' := by ext ⟨_, ⟨x, hx, rfl⟩⟩; change (fn 1 ⟨r x, ⟨x, hx, rfl⟩⟩).1 = _; rw [hfn 1 x hx]; rfl
      map_mul' := fun σ₁ σ₂ => by
        ext ⟨_, ⟨x, hx, rfl⟩⟩; change (fn (σ₁ * σ₂) ⟨r x, ⟨x, hx, rfl⟩⟩).1 = (fn σ₁ (fn σ₂ ⟨_, ⟨x, hx, rfl⟩⟩)).1
        rw [hfn (σ₁ * σ₂) x hx, hfn σ₂ x hx, hfn σ₁ _ (σ₂ ⟨x.1, hx⟩).2]; rfl }

lemma rAutA (hA : GoodA v A) {F : IF (Kv v) (Ωv v)} {M : IF F (Ωv v)} (σ : M ≃ₐ[F] M) (x : A) (hx : (x : Ωv v) ∈ M) :
    ((resAut hA F M σ ⟨rA A x, ⟨x, hx, rfl⟩⟩ : kF A M.toSubfield) : ResidueField A) = rA A ⟨_, galA hA σ x hx⟩ :=
  rAutW hA σ _ x _ hx (⟨x, hx, rfl⟩ : _ ∈ kF A M.toSubfield).choose_spec.2

lemma kFFix (hA : GoodA v A) (F : IF (Kv v) (Ωv v)) [FD (Kv v) F] (M : IF F (Ωv v)) [FD F M] :
    kF A M.toSubfield = kF A ((fixedField (resAut hA F M).ker).map M.val).toSubfield := by
  let I_M := (resAut hA F M).ker; let L := fixedField I_M; let Lsub := (L.map M.val).toSubfield
  let kL := kF A Lsub; let kM := kF A M.toSubfield; let r := rA A
  have hLM : Lsub ≤ M.toSubfield := by rintro _ ⟨y, _, rfl⟩; exact y.2
  refine le_antisymm ?_ (kF_mono hLM)
  have : FD (Kv v) (M.restrictScalars (Kv v)) := fdR F M
  have : Finite kM := finKf hA (M.restrictScalars (Kv v))
  have : Finite kL := Finite.of_injective (Subfield.inclusion (kF_mono hLM)) fun _ _ h => sext (cA (fun z : kM => (z : ResidueField A)) h)
  have : PerfectField kL := inferInstance
  let _ : Algebra kL kM := kFAlg hLM
  have : Finite (M ≃ₐ[F] M) := Finite.of_injective AlgEquiv.toAlgHom AlgEquiv.coe_toAlgHom_injective
  let _ : Fintype I_M := Fintype.ofFinite I_M
  rintro _ ⟨xA, hxM, rfl⟩
  let α : M := ⟨xA.1, hxM⟩; let P : Polynomial M := ∏ σ : I_M, (X - C (σ.1 α))
  have hPf (τ : I_M) : P.map τ.1.toRingHom = P := by
    dsimp [P]; rw [Polynomial.map_prod]; simp_rw [Polynomial.map_sub, map_X, map_C]; exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl
  let PA : Polynomial A := ∏ σ : I_M, (X - C ⟨_, galA hA σ.1 xA hxM⟩)
  have hPAm : PA.map A.subtype = P.map M.val.toRingHom := by
    dsimp [PA, P]; rw [Polynomial.map_prod, Polynomial.map_prod]; exact prod_congr rfl fun _ _ => by simp [Polynomial.map_sub, map_X, map_C, α]
  have hPAc (n : ℕ) : ((PA.coeff n : A) : Ωv v) ∈ Lsub := by
    have hc := cA (fun Q : Polynomial (Ωv v) => Q.coeff n) hPAm; rw [coeff_map, coeff_map] at hc
    exact ⟨P.coeff n, fun τ => by have h := cA (fun Q : Polynomial M => Q.coeff n) (hPf τ); rwa [coeff_map] at h, hc.symm⟩
  have hPAr : PA.map r = (X - C (r xA)) ^ Fintype.card I_M := by
    dsimp [PA]; rw [Polynomial.map_prod]
    have ht (σ : I_M) : (X - C (⟨_, galA hA σ.1 xA hxM⟩ : A)).map r = X - C (r xA) := by
      simp only [Polynomial.map_sub, map_X, map_C]; congr 2; have h := rAutA hA σ.1 xA hxM; rw [MonoidHom.mem_ker.mp σ.2] at h; exact h.symm
    simp_rw [ht]; rw [Finset.prod_const, Finset.card_univ]
  let PL : Polynomial kL := ∑ i ∈ range (PA.natDegree + 1), C ⟨r (PA.coeff i), ⟨PA.coeff i, hPAc i, rfl⟩⟩ * X ^ i
  have hPLm : PL.map kL.subtype = PA.map r := by
    dsimp [PL]; rw [Polynomial.map_sum]; conv_rhs => rw [as_sum_range_C_mul_X_pow PA]
    rw [Polynomial.map_sum]; exact sum_congr rfl fun _ _ => by simp [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  let rM : kM := ⟨r xA, ⟨xA, hxM, rfl⟩⟩
  have hPL0 : PL ≠ 0 := fun h0 => (pow_ne_zero _ (X_sub_C_ne_zero _)) (by rw [← hPAr, ← hPLm, h0, Polynomial.map_zero])
  have hPLe : aeval rM PL = 0 := sext <| by
    change kM.subtype (aeval rM PL) = 0
    rw [aeval_def, hom_eval₂ PL _ kM.subtype rM, ← eval_map, show kM.subtype.comp (alg kL kM) = kL.subtype from rfl, hPLm, hPAr, eval_pow, eval_sub, eval_X, eval_C]
    change (r xA - r xA) ^ Fintype.card I_M = 0; rw [sub_self, zero_pow (Fintype.card_pos_iff.mpr ⟨1⟩).ne']
  have hint : IsIntegral kL rM := ⟨PL * C PL.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hPL0, by rw [eval₂_mul, ← aeval_def, hPLe, zero_mul]⟩
  let μ := minpoly kL rM; have hirr := irreducible_X_sub_C (r xA)
  have hμdvd : μ.map kL.subtype ∣ (X - C (r xA)) ^ Fintype.card I_M := by rw [← hPAr, ← hPLm]; exact Polynomial.map_dvd kL.subtype (minpoly.dvd kL rM hPLe)
  obtain ⟨k, _, hk⟩ := (dvd_prime_pow hirr.prime (Fintype.card I_M)).mp hμdvd
  have hμeq : μ.map kL.subtype = (X - C (r xA)) ^ k := eq_of_monic_of_associated ((minpoly.monic hint).map _) ((monic_X_sub_C _).pow k) hk
  have hk0 : k ≠ 0 := fun h => by
    have hnd := cA natDegree hμeq; rw [natDegree_map_eq_of_injective kL.subtype_injective, h, pow_zero, natDegree_one] at hnd; exact (minpoly.natDegree_pos hint).ne' hnd
  have hk1 : k ≤ 1 := not_lt.mp fun h2 => hirr.not_isUnit
    ((PerfectField.separable_of_irreducible (minpoly.irreducible hint)).map.squarefree _ (by rw [hμeq, ← sq]; exact pow_dvd_pow _ h2))
  rw [show k = 1 by omega, pow_one] at hμeq
  have hc0 := cA (fun Q : Polynomial (ResidueField A) => Q.coeff 0) hμeq; rw [coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at hc0
  have h := kL.neg_mem (show -(r xA) ∈ kL by rw [← hc0]; exact (μ.coeff 0).2); rwa [neg_neg] at h

lemma frKer {F M G : Type*} [Field F] [Field M] [Algebra F M] [FD F M] [IsGalois F M] [Group G]
    (φ : (M ≃ₐ[F] M) →* G) : finrank F (fixedField φ.ker) = Nat.card φ.range := by
  have : Finite (M ≃ₐ[F] M) := Finite.of_injective AlgEquiv.toAlgHom AlgEquiv.coe_toAlgHom_injective
  have : Module.Free F (fixedField φ.ker) := Module.Free.of_divisionRing _ _
  have : Module.Free (fixedField φ.ker) M := Module.Free.of_divisionRing _ _
  have h2 : φ.ker.index = Nat.card φ.range := by rw [Subgroup.index_eq_card]; exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ)
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos_iff.mpr ⟨⟨1, φ.ker.one_mem⟩, inferInstance⟩) <| calc
    finrank F (fixedField φ.ker) * Nat.card φ.ker = finrank F (fixedField φ.ker) * finrank (fixedField φ.ker) M := by rw [finrank_fixedField_eq_card]
    _ = finrank F M := finrank_mul_finrank F (fixedField φ.ker) M
    _ = Nat.card (M ≃ₐ[F] M) := (IsGalois.card_aut_eq_finrank F M).symm
    _ = Nat.card φ.range * Nat.card φ.ker := by rw [← h2, mul_comm, Subgroup.card_mul_index]

lemma vPowFix (hA : GoodA v A) {p : ℕ} (hp : p.Prime)
    (F : IF (Kv v) (Ωv v)) [FD (Kv v) F] (M : IF F (Ωv v)) [FD F M] [IsGalois F M]
    (s : Ωv v) (hs0 : s ≠ 0) (hsF : s ^ p ∈ F) (hsM : s ∈ M)
    (hfix : ∀ σ ∈ (resAut hA F M).ker, σ ⟨s, hsM⟩ = ⟨s, hsM⟩) :
    ∃ c : F, c ≠ 0 ∧ vA A (s ^ p) = vA A (c : Ωv v) ^ p := by
  let va := vA A; obtain ⟨πF, hπF0, hπFl, hπFg⟩ := unifExt hA F
  have hπF0' : (πF : Ωv v) ≠ 0 := fun h => hπF0 (sext h); have hπFp : 0 < va (πF : Ωv v) := v_pos hπF0'
  obtain ⟨k, hk⟩ := hπFg ⟨s ^ p, hsF⟩ (fun h => pow_ne_zero p hs0 (sval h))
  change va (s ^ p) = va (πF : Ωv v) ^ k at hk
  by_cases hdvd : (p : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hdvd
    exact ⟨πF ^ m, zpow_ne_zero m hπF0, by rw [show ((πF ^ m : F) : Ωv v) = (πF : Ωv v) ^ m from map_zpow₀ F.val πF m, map_zpow₀, hk, mul_comm, zpow_mul, zpow_natCast]⟩
  · exfalso
    obtain ⟨r, u, hru⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hp.coprime_iff_not_dvd.mpr fun h => hdvd (Int.natCast_dvd.mpr h)) : IsCoprime (p : ℤ) k)
    let φ := resAut hA F M; let I_M := φ.ker; let L := fixedField I_M; let Lsub := (L.map M.val).toSubfield
    let kF0 := kF A F.toSubfield; let kM := kF A M.toSubfield; let kL := kF A Lsub
    have hFL : F.toSubfield ≤ Lsub := fun x hx => ⟨alg F M ⟨x, hx⟩, L.algebraMap_mem ⟨x, hx⟩, rfl⟩
    have hLM : Lsub ≤ M.toSubfield := by rintro _ ⟨y, _, rfl⟩; exact y.2
    have hFL_eq := frKer φ
    let _ : Algebra F.toSubfield Lsub := (Subfield.inclusion hFL).toAlgebra
    have hrank : finrank F.toSubfield Lsub = Nat.card φ.range :=
      ((Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl F)
        { toFun := fun x : L => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨⟨y.1, hLM y.2⟩, by obtain ⟨z, hz, hzy⟩ := y.2; rwa [show z = ⟨y.1, hLM y.2⟩ from sext hzy] at hz⟩
          left_inv := fun _ => sext (sext rfl), right_inv := fun _ => sext rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
        (RingHom.ext fun _ => sext rfl)).symm).trans hFL_eq
    have : FD F.toSubfield Lsub := Module.finite_of_finrank_pos (by rw [hrank, ← hFL_eq]; exact finrank_pos)
    let ϖ : Ωv v := s ^ u * (πF : Ωv v) ^ r
    have hϖL : ϖ ∈ Lsub := Lsub.mul_mem (Lsub.zpow_mem ⟨⟨s, hsM⟩, fun ⟨σ, hσ⟩ => hfix σ hσ, rfl⟩ u) (Lsub.zpow_mem (hFL πF.2) r)
    have hϖ0 : ϖ ≠ 0 := mul_ne_zero (zpow_ne_zero u hs0) (zpow_ne_zero r hπF0')
    have hϖp : va ϖ ^ p = va (πF : Ωv v) := by
      dsimp [ϖ]; rw [map_mul, map_zpow₀, map_zpow₀, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        mul_comm u (p : ℤ), zpow_mul, zpow_natCast, ← map_pow, hk, ← zpow_mul, ← zpow_add₀ hπFp.ne', show k * u + r * (p : ℤ) = 1 by linear_combination hru, zpow_one]
    have hϖv (i j : Fin p) (a b : F.toSubfield) (ha : a ≠ 0) (hb : b ≠ 0) (heq : va (a : Ωv v) * va ϖ ^ i.1 = va (b : Ωv v) * va ϖ ^ j.1) : i = j := by
      obtain ⟨ka, hka⟩ := hπFg ⟨a.1, a.2⟩ (fun h => ha (sext (sval h)))
      obtain ⟨kb, hkb⟩ := hπFg ⟨b.1, b.2⟩ (fun h => hb (sext (sval h)))
      have hp' := cA (· ^ p) heq
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm i.1 p, pow_mul, hϖp, ← pow_mul, mul_comm j.1 p, pow_mul, hϖp,
        hka, hkb, ← zpow_natCast (_ ^ ka) p, ← zpow_natCast (_ ^ kb) p, ← zpow_mul, ← zpow_mul,
        ← zpow_natCast _ i.1, ← zpow_natCast _ j.1, ← zpow_add₀ hπFp.ne', ← zpow_add₀ hπFp.ne'] at hp'
      have hexp : ka * (p : ℤ) + (i.1 : ℤ) = kb * (p : ℤ) + (j.1 : ℤ) := (zpow_right_strictAnti₀ hπFp hπFl).injective hp'
      have hm := cA (· % (p : ℤ)) hexp
      simp only [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.2),
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr j.2)] at hm; exact Fin.ext (by omega)
    have hreq : kM = kL := kFFix hA F M
    have : FD (Kv v) (M.restrictScalars (Kv v)) := fdR F M
    have : Finite kM := finKf hA (M.restrictScalars (Kv v))
    have : Finite kL := Finite.of_injective (Subfield.inclusion (kF_mono hLM)) fun _ _ h => sext (cA (fun z : kM => (z : ResidueField A)) h)
    let _ : Algebra kF0 kM := kFAlg (FM_le F M); let _ : Algebra kF0 kL := kFAlg hFL
    have : FD kF0 kL := Module.Finite.of_finite; have : FD kF0 kM := Module.Finite.of_finite
    have : Module.Free kF0 kM := Module.Free.of_divisionRing _ _
    set f := finrank kF0 kL; let bL := Module.finBasis kF0 kL
    let uL (j : Fin f) : A := Exists.choose (bL j).2; have huL (j) : (uL j : Ωv v) ∈ Lsub := (Exists.choose_spec (bL j).2).1
    have hlow : p * f ≤ Nat.card φ.range := by
      have hc := (liRam (A := A) hFL hϖL hϖ0 hϖv uL huL
        (by rw [show (fun j : Fin f => (⟨rA A (uL j), ⟨uL j, huL j, rfl⟩⟩ : kL)) = bL from funext fun j => sext (Exists.choose_spec (bL j).2).2]; exact bL.linearIndependent)).fintype_card_le_finrank
      rwa [card_prod, card_fin, card_fin, hrank] at hc
    have hupp : Nat.card φ.range ≤ f := by
      have : Finite (kM →ₐ[kF0] kM) := Finite.of_injective (fun g => g.toFun) DFunLike.coe_injective
      have hfr : finrank kF0 kM = f :=
        (LinearEquiv.mk ⟨⟨fun x => ⟨x.1, hreq ▸ x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (fun x => ⟨x.1, hreq.symm ▸ x.2⟩) (fun _ => rfl) (fun _ => rfl)).finrank_eq
      rw [← hfr]
      exact ((Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
        (Nat.card_le_card_of_injective AlgEquiv.toAlgHom AlgEquiv.coe_toAlgHom_injective)).trans (card_algHom_le_finrank _ _ _)
    have : 1 ≤ f := finrank_pos; have : 2 ≤ p := hp.two_le; nlinarith

end ResidueAndRamification

open scoped Classical in
lemma locUnr (E : Affine ℚ) [E.IsElliptic] (p : ℕ) (hp : p.Prime) : LocUnr E p := by
  intro v A hA ⟨ha₁, ha₂, ha₃, ha₄, ha₆, hΔ, hvp⟩ F hF Q s hs0 hsF hptors hfix
  let W : Affine (Ωv v) := E⁄(Ωv v); have hW : IntW A W := ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩
  have hWΔ : vA A W.Δ = 1 := by change vA A (E.map _).Δ = 1; rwa [WeierstrassCurve.map_Δ]
  have hmemF : (∀ τ : Gal(Ωv v / Kv v), τ ∈ F.fixingSubgroup → τ s = s) →
      ∃ c : F, c ≠ 0 ∧ vA A (s ^ p) = vA A (c : Ωv v) ^ p := fun hall => by
    have := cZ_Kv v; have : Normal (Kv v) (Ωv v) := ⟨fun _ => IsAlgClosed.splits _⟩
    have : Algebra.IsSeparable (Kv v) (Ωv v) := Algebra.IsAlgebraic.isSeparable_of_perfectField
    have : IsGalois (Kv v) (Ωv v) := IsGalois.mk
    exact ⟨⟨s, by rw [← InfiniteGalois.fixedField_fixingSubgroup F]; exact fun ⟨τ, hτ⟩ => hall τ hτ⟩, fun h => hs0 (sval h), map_pow (vA A) s p⟩
  cases Q with
  | zero => exact hmemF fun τ hτ => hfix τ hτ rfl
  | some xQ yQ hQ =>
    by_cases hxQ : 1 < vA A xQ
    · refine hmemF fun τ hτ => hfix τ hτ (sub_eq_zero.mp (e1NoT hW hp hvp ?_ (hptors τ hτ)))
      rw [sub_eq_add_neg]; exact (e1A hW (by change 1 < vA A (τ xQ); rwa [vGal hA]) (e1N hW (P := Point.some xQ yQ hQ) hxQ).1).1
    · push Not at hxQ; have hyQ := vyLe1 hW hQ.1 hxQ
      let K0 : IF F (Ωv v) := adjoin F ({s, xQ, yQ} : Set (Ωv v))
      have : Algebra.IsAlgebraic F (Ωv v) := Algebra.IsAlgebraic.tower_top (K := Kv v) F
      have : FD F K0 := finiteDimensional_adjoin fun z _ => isInt z
      have : IsGalois F (Ωv v) := galI F
      let M := normalClosure F K0 (Ωv v); have : FD F M := normalClosure.is_finiteDimensional F K0 (Ωv v)
      have : IsGalois F M := IsGalois.normalClosure F K0 (Ωv v); have hKM : K0 ≤ M := le_normalClosure K0
      have hsM : s ∈ M := hKM (subset_adjoin F _ (by simp)); have hxM : xQ ∈ M := hKM (subset_adjoin F _ (by simp)); have hyM : yQ ∈ M := hKM (subset_adjoin F _ (by simp))
      refine vPowFix hA hp F M s hs0 hsF hsM fun σ hσ => ?_
      have : Normal (Kv v) (Ωv v) := ⟨fun _ => IsAlgClosed.splits _⟩; have : Normal F (Ωv v) := Normal.tower_top_of_normal (Kv v) F (Ωv v)
      let τ : Gal(Ωv v / Kv v) := (σ.liftNormal (Ωv v)).restrictScalars (Kv v)
      have hτF : τ ∈ F.fixingSubgroup := fun a => AlgEquiv.commutes (σ.liftNormal (Ωv v)) a
      have hτM (z : M) : τ z.1 = ((σ z : M) : Ωv v) := AlgEquiv.liftNormal_commutes σ (Ωv v) z
      have hd (u : Ωv v) (huA : vA A u ≤ 1) (huM : u ∈ M) : vA A (τ u - u) < 1 := by
        rw [hτM ⟨u, huM⟩]; have happ := rAutA hA σ ⟨u, v_le1.mp huA⟩ huM; rw [MonoidHom.mem_ker.mp hσ] at happ; exact (resLt _ _).mp happ.symm
      exact sext ((hτM ⟨s, hsM⟩).symm.trans (hfix τ hτF (sub_eq_zero.mp (e1NoT hW hp hvp
        (subE1 hW hWΔ _ hQ hxQ (hd xQ hxQ hxM) (hd yQ hyQ hyM)) (hptors τ hτF)))))
end H2

namespace Core
open CategoryTheory Limits WeierstrassCurve NumberField IsDedekindDomain QuotientGroup Ideal IntermediateField
open TopRep ContRepresentation ContinuousCohomology
open WeierstrassCurve.Affine (Point)
open WithZero (exp log exp_lt_exp exp_le_exp exp_ne_zero exp_zero exp_add exp_zsmul exp_nsmul exp_log log_one log_le_log)
open Finset (range sum_congr prod_congr univ mem_univ)
open Module (finrank finrank_pos finrank_mul_finrank)
open Fintype (card_prod card_fin linearIndependent_iff)
open Units (mk0 val_mk0 val_mul val_pow_eq_pow_val val_inv_eq_inv_val)
open IsScalarTower (algebraMap_apply)
open scoped Classical Topology Pointwise WithZero

noncomputable section
abbrev AG := Field.absoluteGaloisGroup
abbrev Qmk {G : Type*} [Group G] {N : Subgroup G} (a : G) : G ⧸ N := QuotientGroup.mk a
abbrev PMH {M : Type*} [CommMonoid M] (n : ℕ) : M →* M := powMonoidHom n
abbrev MtoA {α : Type*} (x : Multiplicative α) : α := Multiplicative.toAdd x
abbrev hC {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep k G) := homogeneousCochains X
abbrev gR {K : Type*} [Field K] (E : Affine K) := Affine.galoisRepresentation E
end

section SelmerN
open NumberField.Units UniqueFactorizationMonoid

lemma finV1 {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {x : K} (hx : x ≠ 0) : {v : H1S R | v.valuation K x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite R x).union (HeightOneSpectrum.Support.finite R x⁻¹)).subset fun v hv => ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_; rw [HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀, one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]; exact h
  · exact .inl h

lemma vMod1 {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : H1S R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (Qmk u) = 1 ↔ (n : ℤ) ∣ MtoA (v.valuationOfNeZero u) := by
  change Multiplicative.ofAdd ((MtoA (v.valuationOfNeZero u) : ℤ) : ZMod n) = 1 ↔ _
  rw [ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma finSel (F : Type*) [Field F] [NumberField F] (S : Set (H1S (𝓞 F))) (n : ℕ) [NeZero n]
    (hS : S.Finite) : Finite (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := n)) := by
  set φ := alg (𝓞 F) F; have hφ := IsFractionRing.injective (𝓞 F) F; have hn0 : n ≠ 0 := NeZero.ne n
  have hφ0 : ∀ x : 𝓞 F, x ≠ 0 → φ x ≠ 0 := fun _ h => (map_ne_zero_iff _ hφ).mpr h
  let fs := fundSystem F
  have hu_fin : Finite ((𝓞 F)ˣ ⧸ (PMH n : (𝓞 F)ˣ →* (𝓞 F)ˣ).range) := by
    refine Finite.of_surjective
      (fun p : torsion F × (Fin (rank F) → Fin n) => Qmk (p.1.1 * ∏ i, fs i ^ (p.2 i : ℕ))) fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H u =>
      obtain ⟨⟨ζ, c⟩, hu, _⟩ := exist_unique_eq_mul_prod F u
      have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      let e : Fin (rank F) → Fin n := fun i => ⟨(c i % n).toNat, by have := Int.emod_lt_of_pos (c i) hn; have := Int.emod_nonneg (c i) hn.ne'; omega⟩
      refine ⟨⟨ζ, e⟩, ?_⟩; dsimp only; rw [QuotientGroup.eq]
      refine ⟨∏ i, fs i ^ (c i / (n : ℤ)), ?_⟩
      rw [powMonoidHom_apply, eq_inv_mul_iff_mul_eq, hu, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      congr 1; refine prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast (fs i), ← zpow_natCast (fs i ^ (c i / (n : ℤ))), ← zpow_mul, ← zpow_add]
      congr 1; dsimp only [e]; rw [Int.toNat_of_nonneg (Int.emod_nonneg (c i) hn.ne'), mul_comm, Int.emod_add_mul_ediv]
  let S0 := selmerGroup (R := 𝓞 F) (K := F) (S := ∅) (n := n)
  have hex : ∀ q : S0, ∃ (c : 𝓞 F) (hc : c ≠ 0) (I : nonZeroDivisors (Ideal (𝓞 F))),
      (q : Fˣ ⧸ (PMH n).range) = Qmk (mk0 (φ c) (hφ0 c hc)) ∧ span {c} = (I : Ideal (𝓞 F)) ^ n := fun q => by
    obtain ⟨u, hu⟩ := mk_surjective (q : Fˣ ⧸ (PMH n).range)
    obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 F)) (u : F); dsimp only at had
    have hd0 : (d : 𝓞 F) ≠ 0 := nonZeroDivisors.coe_ne_zero d; have hdF := hφ0 d hd0
    have ha0 : a ≠ 0 := fun h0 => mul_ne_zero u.ne_zero hdF (by simp [h0] at had)
    let c : 𝓞 F := a * (d : 𝓞 F) ^ (n - 1)
    have hc0 : c ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ hd0); have hcF := hφ0 c hc0
    have hqe : (q : Fˣ ⧸ (PMH n).range) = Qmk (mk0 (φ c) hcF) := by
      rw [← hu, QuotientGroup.eq]; refine ⟨mk0 (φ d) hdF, Units.ext ?_⟩
      simp only [powMonoidHom_apply, val_pow_eq_pow_val, val_mul, val_inv_eq_inv_val, val_mk0, c, map_mul, map_pow]
      rw [← had]; field_simp [u.ne_zero]
      change φ d ^ n = φ d * φ d ^ (n - 1); rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)]
    have hsp0 : span ({c} : Set (𝓞 F)) ≠ 0 := mt span_singleton_eq_bot.mp hc0
    let s := normalizedFactors (span ({c} : Set (𝓞 F)))
    have hdiv : ∀ p ∈ s, n ∣ s.count p := fun p hp => by
      have hirr := irreducible_of_normalized_factor p hp
      let v : H1S (𝓞 F) := ⟨p, isPrime_of_prime hirr.prime, hirr.ne_zero⟩
      have hdvd := (vMod1 v n (mk0 (φ c) hcF)).mp (hqe ▸ q.2 v (Set.notMem_empty v))
      have hveq : WithZero.coe (v.valuationOfNeZero (mk0 (φ c) hcF)) = exp (-(multiplicity v.asIdeal (span {c}) : ℤ)) := by
        rw [v.valuationOfNeZero_eq, val_mk0, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hc0]
      have hta : MtoA (v.valuationOfNeZero (mk0 (φ c) hcF)) = -(multiplicity v.asIdeal (span {c}) : ℤ) := by
        rw [WithZero.coe_inj.mp hveq]; rfl
      rw [hta, dvd_neg, Int.natCast_dvd_natCast] at hdvd; rwa [← HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hsp0] at hdvd
    let I : Ideal (𝓞 F) := ∏ p ∈ s.toFinset, p ^ (s.count p / n)
    have hIn : span {c} = I ^ n := by
      rw [← associated_iff_eq.mp (prod_normalizedFactors hsp0), Finset.prod_multiset_count s, ← Finset.prod_pow]
      exact prod_congr rfl fun p hp => by rw [← pow_mul, Nat.div_mul_cancel (hdiv p (Multiset.mem_toFinset.mp hp))]
    exact ⟨c, hc0, ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => hsp0 (by rwa [h0, zero_pow hn0] at hIn)⟩, hqe, hIn⟩
  have hS0 : Finite S0 := by
    choose cOf hcOf IOf hsp using hex
    let Φ : S0 → ClassGroup (𝓞 F) := fun q => ClassGroup.mk0 (IOf q)
    have hfib : ∀ cl, Finite {q : S0 // Φ q = cl} := fun cl =>
      (isEmpty_or_nonempty {q : S0 // Φ q = cl}).elim (fun _ => inferInstance) fun ⟨⟨q₀, hq₀⟩⟩ => by
      let g : ((𝓞 F)ˣ ⧸ (PMH n).range) → Fˣ ⧸ (PMH n).range := fun z =>
        (q₀ : Fˣ ⧸ (PMH n).range) * QuotientGroup.map _ _ (Units.map (φ : 𝓞 F →* F))
          (by rintro _ ⟨u, rfl⟩; exact ⟨Units.map φ u, by simp⟩) z
      have hsr : ∀ q : {q : S0 // Φ q = cl}, ∃ z, g z = q.1.1 := fun ⟨q, hq⟩ => by
        obtain ⟨x, y, hx0, hy0, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp (hq.trans hq₀.symm)
        have hseq : span {x ^ n * cOf q} = span {y ^ n * cOf q₀} := by
          rw [← span_singleton_mul_span_singleton, ← span_singleton_mul_span_singleton,
            ← span_singleton_pow, ← span_singleton_pow, (hsp q).2, (hsp q₀).2, ← mul_pow, ← mul_pow, hxy]
        obtain ⟨ε, hε⟩ := span_singleton_eq_span_singleton.mp hseq.symm
        refine ⟨mk' _ ε, ?_⟩; dsimp only [g]; rw [map_mk', (hsp q).1, (hsp q₀).1, ← mk_mul, QuotientGroup.eq]
        have hxF := hφ0 x hx0; have hyF := hφ0 y hy0; have hc₀F := hφ0 _ (hcOf q₀); have hεn := hφ0 _ ε.ne_zero
        refine ⟨mk0 (φ y / φ x) (div_ne_zero hyF hxF), Units.ext ?_⟩
        simp only [powMonoidHom_apply, val_pow_eq_pow_val, val_mul, val_inv_eq_inv_val, val_mk0, Units.coe_map, MonoidHom.coe_coe]
        have hεF := cA φ hε; simp only [map_mul, map_pow] at hεF
        rw [div_pow]; field_simp [hxF, hc₀F, hεn]; linear_combination hεF
      have : Finite (Set.range g) := Set.finite_range g
      exact Finite.of_injective (fun q : {q : S0 // Φ q = cl} => (⟨q.1.1, hsr q⟩ : Set.range g))
        fun _ _ h => sext (sext (cA (Subtype.val : Set.range g → _) h))
    exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv Φ)
  let _ : Finite S := hS.to_subtype
  let val := selmerGroup.valuation (R := 𝓞 F) (K := F) (S := S) (n := n)
  have hker : Finite val.ker := Finite.of_injective
    (fun x : val.ker => (⟨x.1.1, fun v _ => if hv : v ∈ S then congrFun x.2 ⟨v, hv⟩ else x.1.2 v hv⟩ : S0))
    fun _ _ h => sext (sext (Subtype.mk.inj h))
  refine Finite.of_surjective (fun p : val.range × val.ker => p.1.2.choose * p.2.1) fun g => ?_
  let h : val.range := ⟨val g, g, rfl⟩
  exact ⟨⟨h, ⟨(h.2.choose)⁻¹ * g, by simp [MonoidHom.mem_ker, h.2.choose_spec, h]⟩⟩, by simp⟩

end SelmerN

section ValBridge
noncomputable section

lemma exValE {K L : Type*} [Field K] [Field L] (f : K →+* L) (R : VSR K) :
    ∃ A : VSR L, A.comap f = R := by
  obtain ⟨A, hA, _⟩ := IsLocalRing.exists_factor_valuationRing (f.comp R.subtype)
  let e := (f.comp R.subtype).codRestrict A.toSubring hA
  refine ⟨A, SetLike.ext fun x => ⟨fun hx => ?_, fun hx => hA ⟨x, hx⟩⟩⟩
  by_contra hn; have h0 : x ≠ 0 := fun h => hn (h ▸ R.zero_mem)
  obtain ⟨u, hu⟩ := IsUnit.of_map e ⟨x⁻¹, (R.mem_or_inv_mem x).resolve_left hn⟩ <| isUnit_iff_exists_inv.mpr
    ⟨⟨f x, hx⟩, sext (by change f x⁻¹ * f x = 1; rw [← map_mul, inv_mul_cancel₀ h0, map_one])⟩
  have he : ((↑u⁻¹ : R) : K) = x := mul_left_cancel₀ (inv_ne_zero h0) <| by
    have hh := cA (fun t : R => (t : K)) u.mul_inv
    change ((↑u : R) : K) * ((↑u⁻¹ : R) : K) = 1 at hh; rw [hu] at hh; exact hh.trans (inv_mul_cancel₀ h0).symm
  exact hn (he ▸ (↑u⁻¹ : R).2)

open Polynomial in
lemma exBnd {Ω V Γ : Type*} [Field Ω] [Field V] [Algebra V Ω] [Algebra.IsAlgebraic V Ω]
    [LinearOrderedCommGroupWithZero Γ] (val : Valuation Ω Γ) (y : Ω) :
    ∃ t : V, t ≠ 0 ∧ val y ≤ val (alg V Ω t) := by
  by_contra hcon; push Not at hcon
  have h1 : 1 < val y := by simpa using hcon 1 one_ne_zero
  have h0 : (0 : Γ) < val y := (zero_lt_iff.mpr one_ne_zero).trans h1
  have hc : ∀ t : V, val (alg V Ω t) < val y := fun t => if ht : t = 0 then by simp [ht, h0] else hcon t ht
  set p := minpoly V y; have hm := minpoly.monic (isInt (R := V) y); set n := p.natDegree
  have hroot : aeval y (X ^ n + ∑ i ∈ range n, C (p.coeff i) * X ^ i) = 0 := by rw [← hm.as_sum]; exact minpoly.aeval V y
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at hroot
  have hlt : val (∑ i ∈ range n, alg V Ω (p.coeff i) * y ^ i) < val y ^ n :=
    Valuation.map_sum_lt _ (pow_ne_zero _ h0.ne') fun i hi => by
      rw [map_mul, map_pow]
      exact (mul_lt_mul_of_pos_right (hc _) (pow_pos h0 i)).trans_le ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ h1.le (Finset.mem_range.mp hi)))
  rw [← vneg, ← eq_neg_of_add_eq_zero_left hroot, map_pow] at hlt; exact lt_irrefl _ hlt

lemma le1Val {R K Γ : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [LinearOrderedCommGroupWithZero Γ] (w : H1S R) (u : Valuation K Γ)
    (hint : ∀ r : R, u (alg R K r) ≤ 1) (hlt : ∀ r : R, u (alg R K r) < 1 ↔ r ∈ w.asIdeal)
    {z : K} (hz : w.valuation K z ≤ 1) : u z ≤ 1 ∧ (w.valuation K z < 1 → u z < 1) ∧ (w.valuation K z = 1 → u z = 1) := by
  have hex : ∃ α β : R, β ∉ w.asIdeal ∧ z * alg R K β = alg R K α := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hbK : alg R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero hb)
    have hvb0 : w.intValuation b ≠ 0 := w.intValuation_ne_zero' ⟨b, hb⟩
    set m : ℕ := (-(log (w.intValuation b))).toNat
    have hlog : log (w.intValuation b) ≤ 0 := by
      rw [← log_one]; exact (log_le_log hvb0 one_ne_zero).mpr (w.intValuation_le_one b)
    have hvb : w.intValuation b = exp (-(m : ℤ)) := by rw [Int.toNat_of_nonneg (by omega), neg_neg, exp_log hvb0]
    have hva : w.intValuation a ≤ exp (-(m : ℤ)) := by
      rw [map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap, div_le_one₀ (zero_lt_iff.mpr hvb0)] at hz; exact hz.trans_eq hvb
    obtain ⟨𝔟, h𝔟⟩ := (w.intValuation_le_pow_iff_dvd b m).mp hvb.le
    have hnot : ¬𝔟 ≤ w.asIdeal := fun hle => by
      obtain ⟨𝔠, rfl⟩ := dvd_iff_le.mpr hle
      have := (w.intValuation_le_pow_iff_dvd b (m + 1)).mpr ⟨𝔠, by rw [h𝔟, pow_succ, mul_assoc]⟩
      rw [hvb, exp_le_exp] at this; push_cast at this; omega
    obtain ⟨x, hx𝔟, hxw⟩ := Set.not_subset.mp hnot
    have ha : a ∈ w.asIdeal ^ m := dvd_iff_le.mp ((w.intValuation_le_pow_iff_dvd a m).mp hva) (mem_span_singleton_self a)
    obtain ⟨δ, hδ⟩ := mem_span_singleton.mp (h𝔟 ▸ mul_mem_mul ha hx𝔟)
    exact ⟨δ, x, hxw, by rw [div_mul_eq_mul_div, div_eq_iff hbK, ← map_mul, ← map_mul, hδ, mul_comm]⟩
  obtain ⟨α, β, hβ, hzβ⟩ := hex
  have huβ : u (alg R K β) = 1 := le_antisymm (hint β) (not_lt.mp (mt (hlt β).mp hβ))
  have hwβ : w.valuation K (alg R K β) = 1 := le_antisymm (w.valuation_le_one β) (not_lt.mp (mt (w.valuation_lt_one_iff_mem β).mp hβ))
  have huz : u z = u (alg R K α) := by rw [← hzβ, map_mul, huβ, mul_one]
  have hwz : w.valuation K z = w.valuation K (alg R K α) := by rw [← hzβ, map_mul, hwβ, mul_one]
  refine ⟨huz ▸ hint α, fun h => by rwa [huz, hlt, ← w.valuation_lt_one_iff_mem (K := K), ← hwz], fun h => ?_⟩
  rw [huz]; refine le_antisymm (hint α) (not_lt.mp fun hh => ?_)
  have := (w.valuation_lt_one_iff_mem (K := K) α).mpr ((hlt α).mp hh); rw [← hwz, h] at this; exact lt_irrefl _ this

lemma dvdVal {R K Γ : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [LinearOrderedCommGroupWithZero Γ] (w : H1S R) (u : Valuation K Γ) {p : ℕ}
    (hint : ∀ r : R, u (alg R K r) ≤ 1) (hlt : ∀ r : R, u (alg R K r) < 1 ↔ r ∈ w.asIdeal)
    (a b : Kˣ) (h : u a = u b ^ p) : (p : ℤ) ∣ MtoA (w.valuationOfNeZero a) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := fun h0 => exp_ne_zero (by rw [← hπ, h0, map_zero])
  have hπlt : w.valuation K π < 1 := by rw [hπ, ← exp_zero, exp_lt_exp]; norm_num
  set γ := u π; have hγ1 : γ < 1 := (le1Val w u hint hlt hπlt.le).2.1 hπlt
  have hγ0 : γ ≠ 0 := (Valuation.ne_zero_iff _).mpr hπ0
  have key : ∀ z : Kˣ, u z = γ ^ (-(MtoA (w.valuationOfNeZero z))) := fun z => by
    set n := MtoA (w.valuationOfNeZero z)
    have hone : w.valuation K ((z : K) * π ^ n) = 1 := by
      rw [map_mul, map_zpow₀, (w.valuationOfNeZero_eq z).symm, hπ, ← exp_zsmul]
      change exp n * exp (n • -1) = 1; rw [← exp_add]; simp
    have := (le1Val w u hint hlt hone.le).2.2 hone
    rw [map_mul, map_zpow₀] at this; rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left this
  rw [key a, key b, ← zpow_natCast, ← zpow_mul] at h
  have hinj := zpow_right_injective₀ (zero_lt_iff.mpr hγ0) hγ1.ne h
  exact ⟨MtoA (w.valuationOfNeZero b), by linarith⟩

variable {K : Type*} [Field K] [NumberField K]
local instance : IsGalois K (CK K) := IsGalois.mk



lemma exGlV (v : H1S (𝓞 K)) (A : VSR (CK (Vc v))) (hA : GoodA v A)
    (j : CK K →ₐ[K] CK (Vc v)) (F : IF K (CK K)) {c : CK (Vc v)}
    (hc : c ∈ adjoin (Vc v) (Set.range fun z : F => j (z : CK K))) (hc0 : c ≠ 0) :
    ∃ b : F, b ≠ 0 ∧ vA A c = vA A (j (b : CK K)) := by
  let va := vA A; let eV := alg (Vc v) (CK (Vc v)); let eK := alg K (Vc v)
  set S : Set (CK (Vc v)) := Set.range fun z : F => j (z : CK K)
  have hSmul : S * S ⊆ S := by rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩; exact ⟨a * b, by simp⟩
  have hspan : c ∈ Submodule.span (Vc v) S := by
    have hc' : c ∈ Algebra.adjoin (Vc v) S := by
      rwa [← adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x]
    refine Algebra.adjoin_induction (p := fun x _ => x ∈ Submodule.span (Vc v) S)
      (fun _ hx => Submodule.subset_span hx)
      (fun r => by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩))
      (fun _ _ _ _ hx hy => add_mem hx hy)
      (fun _ _ _ _ hx hy => by have hxy := Submodule.mul_mem_mul hx hy; rw [Submodule.span_mul_span] at hxy; exact Submodule.span_mono hSmul hxy)
      hc'
  obtain ⟨n, f, g, hsum⟩ := Submodule.mem_span_set'.mp hspan; choose z hz using fun i => (g i).2
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := fun h0 => exp_ne_zero (by rw [← hπ, h0, map_zero])
  set ϖV : Vc v := eK π; have hϖVv : Valued.v ϖV = exp (-1 : ℤ) := (v.valuedAdicCompletion_eq_valuation' π).trans hπ
  set ϖ : CK (Vc v) := eV ϖV; have hϖ0 : ϖ ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr hπ0)
  have hϖ1 : va ϖ < 1 := by rw [show va ϖ = vA A (alg (Vc v) (CK (Vc v)) ϖV) from rfl, vA_lt v A hA, hϖVv, ← exp_zero, exp_lt_exp]; norm_num
  have arch : ∀ y : CK (Vc v), ∃ N : ℕ, va (ϖ ^ N * y) < 1 := fun y => by
    obtain ⟨t, ht0, hty⟩ := exBnd va (V := Vc v) y
    have hvt : Valued.v t ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
    set N := (log (Valued.v t) + 1).toNat
    have hNt : va (ϖ ^ N * eV t) < 1 := by
      rw [show ϖ ^ N * eV t = eV (ϖV ^ N * t) by simp [ϖ, eV],
        show va (eV _) = vA A (alg (Vc v) (CK (Vc v)) _) from rfl, vA_lt v A hA, map_mul, map_pow, hϖVv,
        ← exp_log hvt, ← exp_nsmul, ← exp_add, ← exp_zero, exp_lt_exp]
      have := Int.self_le_toNat (log (Valued.v t) + 1); simp only [nsmul_eq_mul, mul_neg, mul_one]; omega
    rw [map_mul] at hNt; exact ⟨N, by rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl hty) hNt⟩
  choose N hN using fun i => arch (j (z i : CK K) / c); set M := ∑ i, N i
  have hMi : ∀ i, va (ϖ ^ M * (j (z i : CK K) / c)) < 1 := fun i => by
    have hle : N i ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [show ϖ ^ M * (j (z i : CK K) / c) = ϖ ^ (M - N i) * (ϖ ^ N i * (j (z i : CK K) / c)) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle], map_mul]
    exact lt_of_le_of_lt ((mul_le_mul' (by rw [map_pow]; exact pow_le_one' hϖ1.le _) le_rfl).trans_eq (one_mul _)) (hN i)
  have approx : ∀ x : Vc v, ∃ z : K, Valued.v (x - eK z) ≤ 1 := fun x => by
    obtain ⟨w, hw, z, rfl⟩ := mem_closure_iff_nhds.mp (HeightOneSpectrum.denseRange_algebraMap K v x)
      {y | Valued.v (y - x) < 1} (Valued.mem_nhds.mpr ⟨1, fun y hy => by simpa using hy⟩)
    exact ⟨z, by rw [Valuation.map_sub_swap]; exact le_of_lt hw⟩
  choose k hk using fun i => approx (f i / ϖV ^ M)
  set b : F := ∑ i, (π ^ M * k i) • z i
  have hjb : j (b : CK K) = ∑ i, alg K (CK (Vc v)) (π ^ M * k i) * j (z i : CK K) := by
    have hcoe : (b : CK K) = ∑ i, (π ^ M * k i) • (z i : CK K) := by push_cast [b]; rfl
    rw [hcoe, map_sum]; exact sum_congr rfl fun i _ => by rw [map_smul, Algebra.smul_def]
  have hdiff : (c - j (b : CK K)) / c = ∑ i, eV (f i / ϖV ^ M - eK (k i)) * (ϖ ^ M * (j (z i : CK K) / c)) := by
    rw [hjb]; conv_lhs => arg 1; arg 1; rw [← hsum]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]; refine sum_congr rfl fun i _ => ?_
    rw [← hz i, Algebra.smul_def, algebraMap_apply K (Vc v) (CK (Vc v))]
    simp only [map_sub, map_mul, map_pow, map_div₀]
    change (eV (f i) * j (z i : CK K) - ϖ ^ M * eV (eK (k i)) * j (z i : CK K)) / c = _
    dsimp only [ϖ] at hϖ0 ⊢; field_simp [hϖ0, hc0]
  have hsmall : va ((c - j (b : CK K)) / c) < 1 := by
    rw [hdiff]; refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [map_mul]; exact lt_of_le_of_lt ((mul_le_mul' ((vA_le v A hA _).mpr (hk i)) le_rfl).trans_eq (one_mul _)) (hMi i)
  have hquot : va (j (b : CK K) / c) = 1 := by
    have h1 := Valuation.map_one_sub_of_lt _ hsmall
    rwa [show 1 - (c - j (b : CK K)) / c = j (b : CK K) / c by field_simp; ring] at h1
  have hc0' : va c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hval : va c = va (j (b : CK K)) := ((div_eq_one_iff_eq hc0').mp (by rwa [← map_div₀])).symm
  exact ⟨b, fun h0 => hc0' (by rw [hval, h0]; simp), hval⟩

lemma exCenV (F : IF K (CK K)) [FD K F] [IsGalois K F] (w : H1S (𝓞 F)) :
    ∃ (v : H1S (𝓞 K)) (j : CK K →ₐ[K] CK (Vc v)) (A : VSR (CK (Vc v))), GoodA v A ∧
      (∀ r : 𝓞 F, vA A (j (alg F (CK K) (alg (𝓞 F) F r))) ≤ 1) ∧
      ∀ r : 𝓞 F, vA A (j (alg F (CK K) (alg (𝓞 F) F r))) < 1 ↔ r ∈ w.asIdeal := by
  let p : Ideal (𝓞 K) := w.asIdeal.comap (alg (𝓞 K) (𝓞 F))
  let v : H1S (𝓞 K) := ⟨p, comap_isPrime _ _, fun h => w.ne_bot (eq_bot_of_comap_eq_bot h)⟩
  obtain ⟨A, hA'⟩ := exValE (alg (Vc v) (CK (Vc v))) Valued.v.valuationSubring
  have hA : GoodA v A := by rw [GoodA, hA']; ext x; exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  let j₀ : CK K →ₐ[K] CK (Vc v) := IsAlgClosed.lift; let va := vA A
  let ι : 𝓞 F →+* CK (Vc v) := (j₀ : CK K →+* CK (Vc v)).comp ((alg F (CK K)).comp (alg (𝓞 F) F))
  have hι (r) : va (ι r) ≤ 1 := v_le1.mpr <| by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp <| (RingOfIntegers.isIntegral_coe r).map_of_comp_eq
      (Int.castRingHom A) ((j₀ : CK K →+* CK (Vc v)).comp (alg F (CK K))) (RingHom.ext_int _ _)
    exact hy ▸ y.2
  let 𝔮 : Ideal (𝓞 F) :=
    { carrier := {r | va (ι r) < 1}
      add_mem' := fun ha hb => by change va (ι (_ + _)) < 1; rw [map_add]; exact Valuation.map_add_lt _ ha hb
      zero_mem' := by change va (ι 0) < 1; rw [map_zero, map_zero]; exact zero_lt_iff.mpr one_ne_zero
      smul_mem' := fun c _ hx => by change va (ι (c * _)) < 1; rw [map_mul, map_mul]; exact lt_of_le_of_lt ((mul_le_mul' (hι c) le_rfl).trans_eq (one_mul _)) hx }
  have h𝔮p : 𝔮.IsPrime := ⟨(ne_top_iff_one _).mpr fun h => by change va (ι 1) < 1 at h; simp at h, fun {x y} hxy => by
    by_contra hc; push Not at hc
    have hx : va (ι x) = 1 := le_antisymm (hι x) (not_lt.mp hc.1); have hy : va (ι y) = 1 := le_antisymm (hι y) (not_lt.mp hc.2)
    change va (ι (x * y)) < 1 at hxy; simp [hx, hy] at hxy⟩
  have h𝔮o : 𝔮.comap (alg (𝓞 K) (𝓞 F)) = p := by
    ext x; rw [mem_comap]; change va (ι (alg (𝓞 K) (𝓞 F) x)) < 1 ↔ _
    have hx : ι (alg (𝓞 K) (𝓞 F) x) = alg K (CK (Vc v)) (alg (𝓞 K) K x) := by
      change j₀ (alg F (CK K) (alg (𝓞 F) F (alg (𝓞 K) (𝓞 F) x))) = _
      rw [← algebraMap_apply (𝓞 K) (𝓞 F) F, algebraMap_apply (𝓞 K) K F, ← algebraMap_apply K F (CK K), j₀.commutes]
    rw [hx, algebraMap_apply K (Vc v) (CK (Vc v)), show va _ = vA A _ from rfl, vA_lt v A hA,
      show Valued.v (alg K (Vc v) (alg (𝓞 K) K x)) = v.valuation K (alg (𝓞 K) K x) from v.valuedAdicCompletion_eq_valuation' _,
      v.valuation_of_algebraMap, v.intValuation_lt_one_iff_mem]
  obtain ⟨σ, hσ⟩ := exists_comap_galRestrict_eq (𝓞 K) K F (𝓞 F) (⟨h𝔮p, ⟨h𝔮o.symm⟩⟩ : 𝔮 ∈ p.primesOver (𝓞 F)) ⟨w.isPrime, ⟨rfl⟩⟩
  let j : CK K →ₐ[K] CK (Vc v) := j₀.comp (σ.liftNormal (CK K) : CK K →ₐ[K] CK K)
  have hj : ∀ r : 𝓞 F, j (alg F (CK K) (alg (𝓞 F) F r)) = ι (galRestrict (𝓞 K) K F (𝓞 F) σ r) := fun r => by
    change j₀ (σ.liftNormal (CK K) (alg F (CK K) (alg (𝓞 F) F r))) = j₀ (alg F (CK K) (alg (𝓞 F) F (galRestrict (𝓞 K) K F (𝓞 F) σ r)))
    rw [algebraMap_galRestrict_apply]; exact cA j₀ (σ.liftNormal_commutes (CK K) _)
  exact ⟨v, j, A, hA, fun r => hj r ▸ hι _, fun r => by rw [hj]; change _ ∈ 𝔮 ↔ _; rw [← hσ, mem_comap]⟩

end
end ValBridge

section CohomBridge
universe u v w

section TopMod
variable {k : Type u} [Ring k] [TopologicalSpace k]

lemma chom {A B : TopModuleCat.{w} k} {f g : A ⟶ B} (h : f = g) (x : A) : f x = g x := ConcreteCategory.congr_hom h x
lemma chomc {A B C : TopModuleCat.{w} k} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (e : CategoryStruct.comp f g = h) (x : A) :
    g (f x) = h x := (ConcreteCategory.comp_apply f g x).symm.trans (chom e x)

lemma isoInj {A B : TopModuleCat.{w} k} (e : A ≅ B) : Function.Injective e.hom := fun a b h => by
  calc a = e.inv (e.hom a) := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

lemma iCycInj (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp)) (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  have key (a) : (e.hom a).1 = K.iCycles i a := (TopModuleCat.kerι_apply _ _).symm.trans (chomc he a)
  exact fun a b h => isoInj e (sext ((key a).trans (h.trans (key b).symm)))

noncomputable def cokerIso (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp)) (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

lemma cokSp (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom = TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

noncomputable def inhom {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep k G) (z : cocycles X 1) : G → X := fun σ => ((hC X).iCycles 1 z).1 1 σ

section Rep
variable {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X : TopRep k G}

lemma cochEq (z : cocycles X 1) (x y : G) : ((hC X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h : (((hC X).d 1 2).hom ((hC X).iCycles 1 z)).1 1 x y = 0 :=
    cA (fun t => t.1 1 x y) (chom ((hC X).iCycles_d 1 2) z)
  have h2 : (((hC X).d 1 2).hom ((hC X).iCycles 1 z)).1 1 x y =
      ((hC X).iCycles 1 z).1 x y - (((hC X).iCycles 1 z).1 1 y - ((hC X).iCycles 1 z).1 1 x) := rfl
  rw [h] at h2; exact sub_eq_zero.mp h2.symm

lemma inhMul (z : cocycles X 1) (σ τ : G) : inhom X z (σ * τ) = inhom X z σ + X.ρ σ (inhom X z τ) := by
  have h2 : X.ρ σ (((hC X).iCycles 1 z).1 (σ⁻¹ * σ) (σ⁻¹ * (σ * τ))) = ((hC X).iCycles 1 z).1 σ (σ * τ) :=
    DFunLike.congr_fun (DFunLike.congr_fun (((hC X).iCycles 1 z).2 σ) σ) (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left, cochEq z σ (σ * τ)] at h2
  show _ = _ + X.ρ σ (((hC X).iCycles 1 z).1 1 τ); rw [h2]; abel

lemma inhπ0 (z : cocycles X 1) (h : π X 1 z = 0) : ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  have h1 : ((hC X).toCycles 0 1).hom.range.mkQ z = (cokerIso (hC X) 0).hom (π X 1 z) := (chom (cokSp (hC X) 0) z).symm
  rw [h, map_zero] at h1
  obtain ⟨b, hb⟩ : z ∈ ((hC X).toCycles 0 1).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  refine ⟨b.1 1, fun σ => ?_⟩
  have h1' : (hC X).iCycles 1 z = (hC X).d 0 1 b := hb ▸ chom ((hC X).toCycles_i 0 1) b
  have h2 : X.ρ σ (b.1 (σ⁻¹ * σ)) = b.1 σ := DFunLike.congr_fun (b.2 σ) σ
  rw [inv_mul_cancel] at h2; show ((hC X).iCycles 1 z).1 1 σ = _; rw [h1', h2]; rfl

lemma π0Inh (z : cocycles X 1) (a : X) (h : ∀ σ, inhom X z σ = X.ρ σ a - a) : π X 1 z = 0 := by
  let f : C(G, X) := ((hC X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by show inhom X z σ + a = _; rw [h σ]; abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := fun g => ContinuousMap.ext fun x => by
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (hC X).X 0 := ⟨f, hmem⟩
  have hb : (hC X).toCycles 0 1 b = z := iCycInj (hC X) 1 <| by
    rw [chomc ((hC X).toCycles_i 0 1) b]; apply sext; ext x y; rw [cochEq z x y, h, h]
    change f y - f x = _; rw [hf, hf]; abel
  rw [← hb]; exact chom ((hC X).toCycles_comp_homologyπ 0 1) b

lemma π_surj (X : TopRep k G) (x : continuousCohomology 1 X) : ∃ z : cocycles X 1, π X 1 z = x := by
  let e := cokerIso (hC X) 0
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective ((hC X).toCycles 0 1) (e.hom x)
  exact ⟨z, isoInj e ((chom (cokSp (hC X) 0) z).trans hz)⟩

lemma inhM0 (φ : H →ₜ* G) (z : cocycles X 1)
    (h : ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0) :
    ∃ a : X, ∀ τ : H, inhom X z (φ τ) = X.ρ (φ τ) a - a := by
  rw [chomc (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z, ConcreteCategory.comp_apply] at h
  obtain ⟨a, ha⟩ := inhπ0 _ h; refine ⟨a, fun τ => ?_⟩
  have h1 := chom (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  have h2 : inhom (res (φ : H →* G) X) (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) τ = inhom X z (φ τ) := by
    show ((hC (res (φ : H →* G) X)).iCycles 1 _).1 1 τ = _; rw [h1]
    show ((hC X).iCycles 1 z).1 (φ 1) (φ τ) = _; rw [map_one]; rfl
  exact h2.symm.trans (ha τ)

end Rep
end TopMod

noncomputable section

def locTr {K : Type*} [Field K] (E : Affine K) (c : AG K → EP E (CK K)) (V : Type*) [Field V] [Algebra K V] : Prop :=
  ∀ j : CK K →ₐ[K] CK V, ∃ P : EP E (CK V),
    ∀ (τ : AG V) (σ : AG K), (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
      pMap j (c σ) = pMap (τ.restrictScalars K).toAlgHom P - P

lemma locTrR {K : Type u} [Field K] (E : Affine K)
    (z : ContinuousCohomology.cocycles.{0, u, u} (gR E) 1) (V : Type u) [Field V] [Algebra K V]
    (h : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (alg K V)) (𝟙 _) 1).hom (π.{0, u, u} (gR E) 1 z) = 0) :
    locTr E (inhom.{0, u, u} (gR E) z) V := by
  intro j
  set φ := Field.absoluteGaloisGroup.map (alg K V)
  obtain ⟨(Q : EP E (CK K)), hQ⟩ := inhM0 φ z h
  let g₀ : CK K →ₐ[K] CK V := IsAlgClosed.lift; let _ : Algebra (CK K) (CK V) := g₀.toAlgebra
  have hg₀ (τ : AG V) (x : CK K) : g₀ ((φ τ).toAlgHom x) = τ.toAlgHom (g₀ x) :=
    AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (CK K) x
  obtain ⟨ρ, hρ⟩ : ∃ ρ : CK K ≃ₐ[K] CK K, ∀ x, j x = g₀ (ρ x) := by
    let e : CK K ≃ₐ[K] g₀.fieldRange := AlgEquiv.ofInjectiveField g₀
    have : Normal K g₀.fieldRange := Normal.of_algEquiv e
    have hmem (x : CK K) : j x ∈ g₀.range := by
      have h1 : j x ∈ (j.comp e.symm.toAlgHom).fieldRange := ⟨e x, by simp⟩
      rw [AlgHom.fieldRange_of_normal (E := g₀.fieldRange)] at h1; exact h1
    let ρ' : CK K →ₐ[K] CK K := e.symm.toAlgHom.comp ((j.codRestrict g₀.range hmem).comp (AlgHom.id K (CK K)))
    exact ⟨AlgEquiv.ofBijective ρ' (Algebra.IsAlgebraic.algHom_bijective ρ'), fun x =>
      (sval (e.apply_symm_apply ⟨j x, hmem x⟩)).symm⟩
  let ρ' : AG K := ρ; let coc : AG K → EP E (CK K) := inhom.{0, u, u} (gR E) z
  let P0 := pMap (ρ'⁻¹).toAlgHom (Q + coc ρ')
  refine ⟨pMap j P0, fun τ σ hτσ => ?_⟩
  set t := φ τ
  have hrs : t * ρ' = ρ' * σ := AlgEquiv.ext fun x => g₀.injective <| by
    show g₀ (t.toAlgHom (ρ x)) = g₀ (ρ (σ.toAlgHom x)); rw [hg₀, ← hρ, ← hρ]; exact hτσ x
  have hs : σ = ρ'⁻¹ * (t * ρ') := by rw [hrs, inv_mul_cancel_left]
  have hmul (a b : AG K) : coc (a * b) = coc a + pMap a.toAlgHom (coc b) := inhMul z a b
  have h1 : coc 1 = 0 := left_eq_add.mp <| by
    have hh := hmul 1 1; rw [mul_one, show (1 : AG K).toAlgHom = AlgHom.id K (CK K) from rfl, Point.map_id'] at hh; exact hh
  have hinv : coc ρ'⁻¹ = -pMap (ρ'⁻¹).toAlgHom (coc ρ') :=
    eq_neg_of_add_eq_zero_left (by have := hmul ρ'⁻¹ ρ'; rw [inv_mul_cancel, h1] at this; exact this.symm)
  have hkey : coc σ = pMap σ.toAlgHom P0 - P0 := by
    have h2 : pMap σ.toAlgHom P0 = pMap (ρ'⁻¹).toAlgHom (pMap t.toAlgHom (Q + coc ρ')) := by
      dsimp only [P0]; rw [Point.map_map, Point.map_map]
      congr 2; exact AlgHom.ext fun x => by
        change (σ * ρ'⁻¹).toAlgHom x = (ρ'⁻¹ * t).toAlgHom x; rw [hs, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    have hQt : coc t = pMap t.toAlgHom Q - Q := hQ τ
    rw [h2, hs, hmul, hmul, hinv, hQt]; dsimp only [P0]; simp only [map_add, map_sub]; abel
  have hcomp : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j := AlgHom.ext fun x => (hτσ x).symm
  change pMap j (coc σ) = _; rw [hkey, map_sub, Point.map_map, hcomp, ← Point.map_map]

end
end CohomBridge

noncomputable section PrimePDescent

variable {K : Type*} [Field K] [NumberField K]
local instance : IsGalois K (CK K) := IsGalois.mk
local instance interNF (F : IF K (CK K)) [FD K F] : NumberField F := NumberField.of_module_finite K F



def PTorCoc (E : Affine K) (p : ℕ) :=
  {d : GK K → EP E (CK K) //
    (∀ P, IsOpen {σ | d σ = P}) ∧
    (∀ σ τ, d (σ * τ) = d σ + pMap σ.toAlgHom (d τ)) ∧
    (∀ σ, p • d σ = 0) ∧
    (∀ v : H1S (𝓞 K), locTr E d (Vc v))}

lemma finPT (E : Affine K) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (hfinT : Finite {P : EP E (CK K) // p • P = 0}) (hloc : LocUnr E p) :
    Finite (PTorCoc E p) := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  let TP := {P : EP E (CK K) // p • P = 0}
  let tc : Set (CK K) := {z | z ^ p = 1} ∪
    {x | ∃ (y : CK K) (h : Affine.Nonsingular (E⁄(CK K)) x y), p • Point.some x y h = 0} ∪
    {y | ∃ (x : CK K) (h : Affine.Nonsingular (E⁄(CK K)) x y), p • Point.some x y h = 0}
  let F : IF K (CK K) := adjoin K tc; let FF := F.fixingSubgroup
  have htc : tc.Finite := by
    let f : Polynomial (CK K) := Polynomial.X ^ p - 1
    have hf : f ≠ 0 := fun h => one_ne_zero (α := CK K) <| by
      have h0 := cA (fun q : Polynomial (CK K) => q.coeff p) h
      simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_one, hp.ne_zero] at h0
    have hr : {z : CK K | z ^ p = 1}.Finite := f.roots.toFinset.finite_toSet.subset fun z hz => by
      simp [Polynomial.mem_roots hf, f, sub_eq_zero.mpr hz]
    refine (hr.union ((Set.finite_range fun P : TP => match P.1 with | .zero => (0 : CK K) | .some x _ _ => x).subset ?_)).union
      ((Set.finite_range fun P : TP => match P.1 with | .zero => (0 : CK K) | .some _ y _ => y).subset ?_)
    · rintro x ⟨y, h, h0⟩; exact ⟨⟨.some x y h, h0⟩, rfl⟩
    · rintro y ⟨x, h, h0⟩; exact ⟨⟨.some x y h, h0⟩, rfl⟩
  have : Finite tc := htc.to_subtype
  have : FD K F := finiteDimensional_adjoin fun x _ => isInt x
  have : Normal K F := normal_iff_forall_map_le.mpr fun σ => by
    rw [adjoin_map, adjoin_le_iff]; rintro _ ⟨z, hz, rfl⟩; refine subset_adjoin K _ ?_
    rcases hz with (hz | ⟨y, h, h0⟩) | ⟨x, h, h0⟩
    · exact .inl (.inl (by change (σ z) ^ p = 1; rw [← map_pow, hz, map_one]))
    · exact .inl (.inr ⟨σ y, (E.baseChange_nonsingular σ.injective z y).mpr h, by change p • pMap σ (.some z y h) = 0; rw [← map_nsmul, h0, map_zero]⟩)
    · exact .inr ⟨σ x, (E.baseChange_nonsingular σ.injective x z).mpr h, by change p • pMap σ (.some x z h) = 0; rw [← map_nsmul, h0, map_zero]⟩
  have : IsGalois K F := IsGalois.mk
  have htf {σ : GK K} (hσ : σ ∈ FF) (P : EP E (CK K)) (hP : p • P = 0) : pMap σ.toAlgHom P = P := by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    cases P with | zero => exact map_zero _ | some x y h =>
      simp only [Point.map_some, Point.some.injEq]
      exact ⟨hσ x (subset_adjoin K _ (.inl (.inr ⟨y, h, hP⟩))), hσ y (subset_adjoin K _ (.inr ⟨x, h, hP⟩))⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (CK K) p
  have hζp : ζ ^ p = 1 := hζ.pow_eq_one; have hζne1 : ζ ≠ 1 := hζ.ne_one hp.one_lt
  have hζ_fix : ∀ τ ∈ FF, τ ζ = ζ := fun τ hτ => (mem_fixingSubgroup_iff _ _).mp hτ ζ (subset_adjoin K _ (.inl (.inl hζp)))
  let TS : AddSubgroup (EP E (CK K)) :=
    { carrier := {P | p • P = 0}, zero_mem' := nsmul_zero p,
      add_mem' := fun h1 h2 => by change p • (_ + _) = 0; rw [nsmul_add, h1, h2, add_zero],
      neg_mem' := fun {P} hP => by change p • (-P) = 0; rw [smul_neg, hP, neg_zero] }
  let _ : Module (ZMod p) TS := AddCommGroup.zmodModule fun P : TS => sext P.2
  have hrad : ∀ (d : PTorCoc E p) (σ : GK K), σ ∈ FF → d.1 σ ≠ 0 →
      ∃ s : CK K, s ≠ 0 ∧ s ^ p ∈ F ∧ σ s ≠ s ∧ ∀ τ ∈ FF, d.1 τ = 0 → τ s = s := fun d σ hσ hne => by
    have hd := d.2.2.2.1; let mkT (τ : GK K) : TS := ⟨d.1 τ, hd τ⟩
    have hom (τ₁ : GK K) (h₁ : τ₁ ∈ FF) (τ₂ : GK K) : d.1 (τ₁ * τ₂) = d.1 τ₁ + d.1 τ₂ :=
      (d.2.2.1 τ₁ τ₂).trans (cA _ (htf h₁ _ (hd τ₂)))
    have hd1 : d.1 1 = 0 := add_left_cancel (a := d.1 1) <| by have hh := hom 1 (one_mem _) 1; rw [mul_one] at hh; rw [add_zero]; exact hh.symm
    have hdi (τ : GK K) (hτ : τ ∈ FF) : d.1 τ⁻¹ = -d.1 τ :=
      eq_neg_of_add_eq_zero_left <| by have hh := hom τ⁻¹ (inv_mem hτ) τ; rw [inv_mul_cancel, hd1] at hh; exact hh.symm
    have hdp (k : ℕ) (τ : GK K) (hτ : τ ∈ FF) : d.1 (τ ^ k) = k • d.1 τ := by
      induction k with | zero => simpa using hd1 | succ k ih => rw [pow_succ', hom τ hτ, ih, succ_nsmul']
    let B := Module.Basis.ofVectorSpace (ZMod p) TS
    obtain ⟨i₀, hi₀⟩ : ∃ i, B.repr (mkT σ) i ≠ 0 := by
      by_contra h; push Not at h; exact hne (sval (B.repr.injective ((Finsupp.ext h).trans (map_zero _).symm)))
    let φ : TS →ₗ[ZMod p] ZMod p := (B.repr (mkT σ) i₀)⁻¹ • B.coord i₀
    have hφσ : φ (mkT σ) = 1 := by simp [φ, inv_mul_cancel₀ hi₀]
    have hφm (τ₁ : GK K) (h₁ : τ₁ ∈ FF) (τ₂ : GK K) : φ (mkT (τ₁ * τ₂)) = φ (mkT τ₁) + φ (mkT τ₂) := by
      rw [show mkT (τ₁ * τ₂) = mkT τ₁ + mkT τ₂ from sext (hom τ₁ h₁ τ₂), map_add]
    have hφp (k : ℕ) : φ (mkT (σ ^ k)) = (k : ZMod p) := by
      rw [show mkT (σ ^ k) = k • mkT σ from sext (hdp k σ hσ), map_nsmul, hφσ, nsmul_eq_mul, mul_one]
    have hφi (τ : GK K) (hτ : τ ∈ FF) : φ (mkT τ⁻¹) = -φ (mkT τ) := by
      rw [show mkT τ⁻¹ = -mkT τ from sext (hdi τ hτ), map_neg]
    let H' : Subgroup (GK K) :=
      { carrier := {τ | τ ∈ FF ∧ φ (mkT τ) = 0}
        mul_mem' := fun ⟨ha, hφa⟩ ⟨hb, hφb⟩ => ⟨mul_mem ha hb, by rw [hφm _ ha, hφa, hφb, add_zero]⟩
        one_mem' := ⟨one_mem _, by rw [show mkT 1 = 0 from sext hd1, map_zero]⟩
        inv_mem' := fun ⟨ha, hφa⟩ => ⟨inv_mem ha, by rw [hφi _ ha, hφa, neg_zero]⟩ }
    have hHo : IsOpen (H' : Set (GK K)) := by
      have hset : (H' : Set (GK K)) = (FF : Set (GK K)) ∩ ⋃ P : {P : TS // φ P = 0}, {τ | d.1 τ = P.1.1} := by
        ext τ; simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, H']
        exact ⟨fun ⟨hτ, hφ⟩ => ⟨hτ, ⟨mkT τ, hφ⟩, rfl⟩, fun ⟨hτ, ⟨P, hP⟩, hτP⟩ => ⟨hτ, by rw [show mkT τ = P from sext hτP, hP]⟩⟩
      rw [hset]; exact (fixingSubgroup_isOpen F).inter (isOpen_iUnion fun P => d.2.1 P.1.1)
    let M := fixedField H'
    have hMf : M.fixingSubgroup = H' := InfiniteGalois.fixingSubgroup_fixedField ⟨H', H'.isClosed_of_isOpen hHo⟩
    let g : Fin p → (M →ₐ[K] CK K) := fun k => (σ ^ k.1).toAlgHom.comp M.val
    have hgi : Function.Injective g := fun i j hij => by
      wlog hle : i.1 ≤ j.1 generalizing i j; · exact (this j i hij.symm (le_of_not_ge hle)).symm
      have hfixM : σ ^ (j.1 - i.1) ∈ M.fixingSubgroup := (mem_fixingSubgroup_iff _ _).mpr fun x hx => by
        have heq : (σ ^ i.1) x = (σ ^ j.1) x := cA (fun f : M →ₐ[K] CK K => f ⟨x, hx⟩) hij
        rw [show σ ^ j.1 = σ ^ i.1 * σ ^ (j.1 - i.1) by rw [← pow_add, Nat.add_sub_cancel' hle], AlgEquiv.mul_apply] at heq
        exact (σ ^ i.1).injective heq.symm
      rw [hMf] at hfixM
      have h0 : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp (hφp _ ▸ hfixM.2)) (Nat.sub_lt_of_lt j.2)
      exact Fin.ext (by omega)
    have hlin := (linearIndependent_algHom_toLinearMap K M (CK K)).comp g hgi
    obtain ⟨x, hxne⟩ : ∃ x : M, (∑ k : Fin p, ζ ^ (p - k.1) • (g k).toLinearMap) x ≠ 0 := by
      by_contra h; push Not at h
      have := linearIndependent_iff.mp hlin (fun k : Fin p => ζ ^ (p - k.1)) (LinearMap.ext h) ⟨0, hp.pos⟩
      simp only [Nat.sub_zero, hζp] at this; exact one_ne_zero this
    set s : CK K := ∑ k : Fin p, ζ ^ (p - k.1) * (σ ^ k.1) (x : CK K)
    have hs0 : s ≠ 0 := by rwa [LinearMap.sum_apply] at hxne
    have hσpx : (σ ^ p) (x : CK K) = x := (mem_fixedField_iff H' _).mp x.2 (σ ^ p) ⟨pow_mem hσ p, by rw [hφp p, ZMod.natCast_self]⟩
    have hσs : σ s = ζ * s := by
      rw [show σ s = ∑ k : Fin p, ζ ^ (p - k.1) * (σ ^ (k.1 + 1)) (x : CK K) by
          rw [map_sum]; exact sum_congr rfl fun k _ => by rw [map_mul, map_pow, hζ_fix σ hσ, pow_succ', AlgEquiv.mul_apply],
        show ζ * s = ∑ k : Fin p, ζ ^ (p - k.1 + 1) * (σ ^ k.1) (x : CK K) by
          rw [Finset.mul_sum]; exact sum_congr rfl fun k _ => by rw [← mul_assoc, pow_succ', mul_comm ζ]]
      refine Fintype.sum_equiv (Equiv.addRight (1 : Fin p)) _ _ fun k => ?_
      change _ = ζ ^ (p - (k + 1).1 + 1) * (σ ^ (k + 1).1) (x : CK K)
      by_cases hk : k.1 + 1 < p
      · rw [show (k + 1).1 = k.1 + 1 by simp [Fin.val_add, Nat.mod_eq_of_lt hk], show p - (k.1 + 1) + 1 = p - k.1 by omega]
      · have hk' : k.1 + 1 = p := by omega
        rw [show (k + 1).1 = 0 by simp [Fin.val_add, hk'], hk', hσpx, pow_zero, AlgEquiv.one_apply,
          show p - k.1 = 1 by omega, pow_one, Nat.sub_zero, pow_succ, hζp, one_mul]
    have hsH (h : GK K) (hh : h ∈ H') : h s = s := by
      rw [map_sum]; refine sum_congr rfl fun k _ => ?_; rw [map_mul, map_pow, hζ_fix h hh.1]; congr 1
      have hsk : σ ^ k.1 ∈ FF := pow_mem hσ k.1
      have hcj : (σ ^ k.1)⁻¹ * h * σ ^ k.1 ∈ H' := ⟨mul_mem (mul_mem (inv_mem hsk) hh.1) hsk, by
        rw [hφm _ (mul_mem (inv_mem hsk) hh.1), hφm _ (inv_mem hsk), hh.2, add_zero, hφi _ hsk, neg_add_cancel]⟩
      simpa [mul_assoc] using cA (σ ^ k.1) ((mem_fixedField_iff H' _).mp x.2 _ hcj)
    have hτs (τ : GK K) (hτ : τ ∈ FF) : τ s = ζ ^ (φ (mkT τ)).val * s := by
      set j := (φ (mkT τ)).val; have hsj : σ ^ j ∈ FF := pow_mem hσ j
      have hrem : (σ ^ j)⁻¹ * τ ∈ H' := ⟨mul_mem (inv_mem hsj) hτ, by rw [hφm _ (inv_mem hsj), hφi _ hsj, hφp j, ZMod.natCast_zmod_val, neg_add_cancel]⟩
      have hsp (m : ℕ) : (σ ^ m) s = ζ ^ m * s := by
        induction m with | zero => simp | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hζ_fix σ hσ, hσs, pow_succ']; ring
      rw [show τ = σ ^ j * ((σ ^ j)⁻¹ * τ) by group, AlgEquiv.mul_apply, hsH _ hrem, hsp j]
    have hspF : s ^ p ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, mem_fixedField_iff]
      intro τ hτ; rw [map_pow, hτs τ hτ, mul_pow, ← pow_mul, mul_comm _ p, pow_mul, hζp, one_pow, one_mul]
    refine ⟨s, hs0, hspF, fun h => (mul_eq_zero.mp (show (ζ - 1) * s = 0 by rw [hσs] at h; linear_combination h)).elim (sub_ne_zero.mpr hζne1) hs0,
      fun τ hτ h0 => hsH τ ⟨hτ, by rw [show mkT τ = 0 from sext h0, map_zero]⟩⟩
  let Good (w : H1S (𝓞 F)) : Prop :=
    w.valuation F (alg K F E.a₁) ≤ 1 ∧ w.valuation F (alg K F E.a₂) ≤ 1 ∧ w.valuation F (alg K F E.a₃) ≤ 1 ∧
    w.valuation F (alg K F E.a₄) ≤ 1 ∧ w.valuation F (alg K F E.a₆) ≤ 1 ∧
    w.valuation F (alg K F E.Δ) = 1 ∧ w.valuation F (p : F) = 1
  let S : Set (H1S (𝓞 F)) := {w | ¬Good w}
  have hS : S.Finite := by
    have hle (x : F) : {w : H1S (𝓞 F) | ¬w.valuation F x ≤ 1}.Finite :=
      if hx : x = 0 then Set.finite_empty.subset fun _ hw => hw (by simp [hx]) else (finV1 hx).subset fun _ hw h1 => hw h1.le
    refine ((({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Finset K).finite_toSet.biUnion fun a _ => hle (alg K F a)).union
      (finV1 ((map_ne_zero _).mpr E.isUnit_Δ.ne_zero))).union (finV1 (Nat.cast_ne_zero (R := F).mpr hp.ne_zero)) |>.subset fun w hw => by
        by_contra h; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          Set.mem_ofPred_eq, not_or, not_exists, not_not] at h
        exact hw ⟨h.1.1 E.a₁ (.inl rfl), h.1.1 E.a₂ (.inr (.inl rfl)), h.1.1 E.a₃ (.inr (.inr (.inl rfl))),
          h.1.1 E.a₄ (.inr (.inr (.inr (.inl rfl)))), h.1.1 E.a₆ (.inr (.inr (.inr (.inr rfl)))), h.1.2, h.2⟩
  let Sel := selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := p)
  have : Finite Sel := finSel F S p hS
  let rep (m : Sel) : Fˣ := Quotient.out m.1
  choose r hr using fun m : Sel => IsAlgClosed.exists_pow_nat_eq (((rep m : Fˣ) : F) : CK K) hp.pos
  have : FD K (adjoin K (Set.range r)) := finiteDimensional_adjoin fun x _ => isInt x
  let N := F ⊔ adjoin K (Set.range r)
  have hvan (d : PTorCoc E p) (σ : GK K) (hσ : σ ∈ N.fixingSubgroup) : d.1 σ = 0 := by
    by_contra hne
    obtain ⟨s, hs0, hsp, hσs, hfix⟩ := hrad d σ (fixingSubgroup_antitone le_sup_left hσ) hne
    let a : F := ⟨s ^ p, hsp⟩
    have ha0 : a ≠ 0 := fun h => hs0 ((pow_eq_zero_iff hp.ne_zero).mp (sval h))
    have hmem : (Qmk (mk0 a ha0) : Fˣ ⧸ (PMH p : Fˣ →* _).range) ∈ Sel := fun w hw => by
      rw [vMod1]; have hgood : Good w := not_not.mp hw
      obtain ⟨v, j, A, hA, hint, hlt⟩ := exCenV F w; let va := vA A
      let u : Valuation F A.ValueGroup := A.valuation.comap ((j : CK K →+* CK (Vc v)).comp (alg F (CK K)))
      have hle_u (z : F) (hz : w.valuation F z ≤ 1) : u z ≤ 1 := (le1Val w u hint hlt hz).1
      have heq_u (z : F) (hz : w.valuation F z = 1) : u z = 1 := (le1Val w u hint hlt hz.le).2.2 hz
      have hK (q : K) : u (alg K F q) = va (alg K (CK (Vc v)) q) := by change va (j (alg K (CK K) q)) = _; rw [j.commutes]
      have hpv : va (p : CK (Vc v)) = 1 := by
        have h1 := heq_u _ hgood.2.2.2.2.2.2; change va (j ((p : F) : CK K)) = 1 at h1
        rwa [show ((p : F) : CK K) = (p : CK K) from map_natCast (alg F (CK K)) p, map_natCast] at h1
      let Floc := adjoin (Vc v) (Set.range fun z : F => j (z : CK K))
      have hFloc : FD (Vc v) Floc := by
        let B := Module.finBasis K F
        have hsub : Floc ≤ adjoin (Vc v) (Set.range fun i => j (B i : CK K)) := by
          rw [adjoin_le_iff]; rintro _ ⟨z, rfl⟩; dsimp only; rw [← B.sum_repr z, AddSubmonoidClass.coe_finsetSum, map_sum]
          refine sum_mem fun i _ => ?_
          rw [show ((B.repr z i • B i : F) : CK K) = alg K (CK K) (B.repr z i) * (B i : CK K) by rw [Algebra.smul_def]; rfl,
            map_mul, j.commutes, algebraMap_apply K (Vc v) (CK (Vc v))]
          exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩)
        have : FD (Vc v) (adjoin (Vc v) (Set.range fun i => j (B i : CK K))) := finiteDimensional_adjoin fun x _ => isInt x
        exact Module.Finite.of_injective (inclusion hsub).toLinearMap (inclusion hsub).injective
      obtain ⟨Q, hQcoc⟩ := d.2.2.2.2 v j
      have hcompat (τ : Gal(CK (Vc v) / Vc v)) : ∃ σ' : GK K, ∀ x, τ (j x) = j (σ' x) := by
        let _ : Algebra (CK K) (CK (Vc v)) := j.toRingHom.toAlgebra
        let _ : IsScalarTower K (CK K) (CK (Vc v)) := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
        exact ⟨(τ.restrictScalars K).restrictNormal (CK K), fun x => ((τ.restrictScalars K).restrictNormal_commutes (CK K) x).symm⟩
      obtain ⟨c, hc0, hvc⟩ := hloc v A hA ⟨hK E.a₁ ▸ hle_u _ hgood.1, hK E.a₂ ▸ hle_u _ hgood.2.1,
        hK E.a₃ ▸ hle_u _ hgood.2.2.1, hK E.a₄ ▸ hle_u _ hgood.2.2.2.1, hK E.a₆ ▸ hle_u _ hgood.2.2.2.2.1,
        hK E.Δ ▸ heq_u _ hgood.2.2.2.2.2.1, hpv⟩ Floc hFloc Q (j s) ((map_ne_zero j).mpr hs0)
        (by rw [← map_pow]; exact subset_adjoin _ _ ⟨a, rfl⟩)
        (fun τ _ => by obtain ⟨σ', hσ'⟩ := hcompat τ; rw [← hQcoc τ σ' hσ', ← map_nsmul, d.2.2.2.1 σ', map_zero])
        (fun τ hτ hτQ => by
          obtain ⟨σ', hσ'⟩ := hcompat τ
          have hσ'F : σ' ∈ FF := (mem_fixingSubgroup_iff _ _).mpr fun z hz =>
            j.injective ((hσ' z).symm.trans ((mem_fixingSubgroup_iff _ _).mp hτ (j z) (subset_adjoin _ _ ⟨⟨z, hz⟩, rfl⟩)))
          have hd0 : d.1 σ' = 0 := by
            have hjd : pMap j (d.1 σ') = 0 := by rw [hQcoc τ σ' hσ', hτQ, sub_self]
            cases hdv : d.1 σ' with | zero => rfl | some x y h => rw [hdv, Point.map_some] at hjd; cases hjd
          rw [hσ' s, hfix σ' hσ'F hd0])
      obtain ⟨b, hb0, hb⟩ := exGlV v A hA j F c.2 (Subtype.coe_ne_coe.mpr hc0)
      exact dvdVal w u hint hlt (mk0 a ha0) (mk0 b hb0) (by change va (j (s ^ p)) = va (j (b : CK K)) ^ p; rw [map_pow, hvc, hb])
    set m : Sel := ⟨_, hmem⟩
    obtain ⟨q, hq⟩ := QuotientGroup.eq.mp (out_eq' m.1 : Qmk (rep m) = m.1)
    have hq' : ((q : F) : CK K) ^ p * (((rep m : Fˣ) : F) : CK K) = s ^ p := by
      have h1 := cA (fun t : Fˣ => ((t : F) : CK K)) hq
      simp only [powMonoidHom_apply, val_pow_eq_pow_val, val_mul, val_inv_eq_inv_val, val_mk0, IntermediateField.coe_pow, IntermediateField.coe_mul, IntermediateField.coe_inv] at h1
      have hne' : (((rep m : Fˣ) : F) : CK K) ≠ 0 := fun h => Units.ne_zero (rep m) (sext h)
      rw [h1]; field_simp; ring
    have hqr0 : ((q : F) : CK K) * r m ≠ 0 := fun h0 => hs0 ((pow_eq_zero_iff hp.ne_zero).mp <| by rw [← hq', ← hr m, ← mul_pow, h0, zero_pow hp.ne_zero])
    have hrat : (s / (((q : F) : CK K) * r m)) ^ p = 1 := by rw [div_pow, mul_pow, hr m, hq', div_self (pow_ne_zero p hs0)]
    have hsN : s ∈ N := by
      rw [← div_mul_cancel₀ s hqr0]
      exact mul_mem ((le_sup_left : F ≤ N) (subset_adjoin K _ (.inl (.inl hrat))))
        (mul_mem ((le_sup_left : F ≤ N) (q : F).2) ((le_sup_right : _ ≤ N) (subset_adjoin K _ ⟨m, rfl⟩)))
    exact hσs ((mem_fixingSubgroup_iff _ _).mp hσ s hsN)
  let QG := GK K ⧸ N.fixingSubgroup
  have : Finite QG := Nat.finite_of_card_ne_zero <| by
    change N.fixingSubgroup.index ≠ 0; rw [← finrank_eq_fixingSubgroup_index]; exact finrank_pos.ne'
  refine Finite.of_injective (β := QG → TP) (fun d q => ⟨d.1 q.out, d.2.2.2.1 q.out⟩) fun d d' hdd => ?_
  have key (d : PTorCoc E p) (σ : GK K) : d.1 (Qmk σ : QG).out = d.1 σ := by
    obtain ⟨k, hk⟩ := mk_out_eq_mul N.fixingSubgroup σ
    have h := d.2.2.1 σ k.1; rw [hvan d k.1 k.2, map_zero, add_zero] at h; exact (cA d.1 hk).trans h
  exact sext (funext fun σ => by rw [← key d σ, ← key d' σ]; exact sval (congrFun hdd (Qmk σ)))

lemma finSha {K : Type} [Field K] [NumberField K] (E : Affine K) [E.IsElliptic] (p : ℕ) (hp : p.Prime)
    (hsurj : Function.Surjective (fun P : EP E (CK K) => p • P))
    (hfinT : Finite {P : EP E (CK K) // p • P = 0}) (hloc : LocUnr E p) :
    Finite {x : E.tateShafarevich // p • x = 0} := by
  have : Finite (PTorCoc E p) := finPT E p hp hfinT hloc
  have hcl (x : CK K) : IsLocallyConstant (fun σ : GK K => σ x) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => by
      filter_upwards [((stabilizer_isOpen_of_isIntegral (K := K) x).preimage (continuous_const_mul σ⁻¹)).mem_nhds (x := σ) (by simp)] with τ ht
      simpa using cA σ (show (σ⁻¹ * τ) x = x from ht)
  have hgo (Q : EP E (CK K)) : IsLocallyConstant (fun σ : GK K => pMap σ.toAlgHom Q) := by
    cases Q with | zero => exact IsLocallyConstant.const _ | some x y h =>
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
      filter_upwards [(hcl x).eventually_eq σ, (hcl y).eventually_eq σ] with τ hx hy
      simp only [Point.map_some, Point.some.injEq]; exact ⟨hx, hy⟩
  let ρE := gR E; let SP := {x : E.tateShafarevich // p • x = 0}; let π1 := π.{0, 0, 0} ρE 1; let ih := inhom.{0, 0, 0} ρE
  let zOf (x : SP) := (π_surj.{0, 0, 0} ρE x.1.1).choose
  let cocOf (x) : GK K → EP E (CK K) := ih (zOf x)
  have hzOf (x) : π1 (zOf x) = x.1.1 := (π_surj.{0, 0, 0} ρE x.1.1).choose_spec
  have hQex (x : SP) : ∃ Q : EP E (CK K), ∀ σ : GK K, p • cocOf x σ = pMap σ.toAlgHom (p • Q) - p • Q := by
    have h0 : π1 (p • zOf x) = 0 := by
      have hm := map_nsmul (ConcreteCategory.hom π1) p (zOf x)
      change π1 (p • zOf x) = p • π1 (zOf x) at hm; rw [hm, hzOf x]; exact sval x.2
    obtain ⟨P, hP⟩ := inhπ0 _ h0; obtain ⟨Q, rfl⟩ := hsurj P
    exact ⟨Q, fun σ => (show ih (p • zOf x) σ = p • cocOf x σ by show ((hC _).iCycles 1 (p • zOf x)).1 1 σ = _; rw [map_nsmul]; rfl) ▸ hP σ⟩
  choose QOf hQOf using hQex
  let toD (x : SP) : PTorCoc E p :=
    ⟨fun σ => cocOf x σ - (pMap σ.toAlgHom (QOf x) - QOf x),
      ((IsLocallyConstant.iff_isOpen_fiber.mpr fun P => by
          have : DiscreteTopology ρE.V := ⟨ρE.hV3.ext_iff.mpr fun _ => Iff.rfl⟩
          exact (((hC _).iCycles 1 (zOf x)).1 1).continuous.isOpen_preimage {P} (isOpen_discrete _)).comp₂
        (hgo (QOf x)) (fun a b => a - (b - QOf x))).isOpen_fiber,
      fun σ τ => by
        dsimp only; have hm : cocOf x (σ * τ) = cocOf x σ + pMap σ.toAlgHom (cocOf x τ) := inhMul (zOf x) σ τ
        rw [hm, map_sub, map_sub, Point.map_map]; change _ - (pMap (σ.toAlgHom.comp τ.toAlgHom) (QOf x) - QOf x) = _; abel,
      fun σ => by dsimp only; simp only [nsmul_sub, hQOf x σ, map_nsmul, sub_self],
      fun v j => by
        obtain ⟨P, hP⟩ := locTrR E (zOf x) _ ((mem_tateShafarevich _ _ _ _).mp (hzOf x ▸ x.1.2).2 v) j
        refine ⟨P - pMap j (QOf x), fun τ σ h => ?_⟩; dsimp only
        have hP' : pMap j (cocOf x σ) = pMap (τ.restrictScalars K).toAlgHom P - P := hP τ σ h
        have he : j.comp σ.toAlgHom = (τ.restrictScalars K).toAlgHom.comp j := AlgHom.ext fun a => (h a).symm
        simp only [map_sub, hP', Point.map_map, he]; abel⟩
  refine Finite.of_injective toD fun x y hxy => sext <| sext ?_
  have hdiff (σ : GK K) : ih (zOf x - zOf y) σ = pMap σ.toAlgHom (QOf x - QOf y) - (QOf x - QOf y) := by
    have hσ := congrFun (sval hxy) σ; dsimp only [toD] at hσ
    have hsub : (ih (zOf x - zOf y) σ : EP E (CK K)) = cocOf x σ - cocOf y σ := by
      show ((hC _).iCycles 1 (zOf x - zOf y)).1 1 σ = _; rw [map_sub]; rfl
    rw [hsub, map_sub]; linear_combination (norm := abel) hσ
  have h0 := π0Inh (zOf x - zOf y) (QOf x - QOf y) hdiff
  have hsub := map_sub (ConcreteCategory.hom π1) (zOf x) (zOf y)
  change π1 (zOf x - zOf y) = π1 (zOf x) - π1 (zOf y) at hsub; rw [h0, hzOf x, hzOf y] at hsub; exact sub_eq_zero.mp hsub.symm

end PrimePDescent
end Core

open WeierstrassCurve in
open scoped Classical in
theorem finite_sha_p
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ) (hp : p.Prime) :
    Finite {x : E.tateShafarevich // p • x = 0} := by
  have : (E⁄(CK ℚ)).IsElliptic := inferInstanceAs (E.map (alg ℚ (CK ℚ))).IsElliptic
  have h1 := H1.surjFin (E⁄(CK ℚ)) p hp
  exact Core.finSha E p hp h1.1 h1.2 (H2.locUnr E p hp)

end OMA_ShaP

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2.H1 :=
  fun E _ p hp => OMA_ShaP.finite_sha_p E p hp
