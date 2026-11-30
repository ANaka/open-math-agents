import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2
import Mathlib

/-!
Ultra-compact Mordell-Weil theorem over number fields.

Standalone proof of `Module.Finite ℤ E.Point` for every elliptic curve `E` over a number field `K`.
-/

namespace OMA_MWNF

open WeierstrassCurve WeierstrassCurve.Affine Height Height.AdmissibleAbsValues
open IsDedekindDomain NumberField Polynomial QuotientGroup QuotientAddGroup Ideal

section Heights

variable {K : Type*} [Field K]

lemma quad_root_le (v : AbsoluteValue K ℝ) {c : ℝ} (hc1 : 1 ≤ c)
    (htri : ∀ x y : K, v (x - y) ≤ c * max (v x) (v y))
    {r s t u : K} (hr : r ^ 2 = t * r - s * u) :
    v r ≤ c * max (max (v s) (v t)) (v u) := by
  set M := max (max (v s) (v t)) (v u)
  have hM0 : 0 ≤ M := le_trans (v.nonneg u) (le_max_right _ _)
  have hvs : v s ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hvt : v t ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hvu : v u ≤ M := le_max_right _ _
  by_contra hlt
  push Not at hlt
  have hsq : v r ^ 2 ≤ max (c * (M * v r)) (c * M ^ 2) := by
    rw [← mul_max_of_nonneg _ _ (by linarith : 0 ≤ c)]
    calc v r ^ 2 = v (r ^ 2) := (map_pow v r 2).symm
      _ = v (t * r - s * u) := by rw [hr]
      _ ≤ c * max (v (t * r)) (v (s * u)) := htri _ _
      _ = c * max (v t * v r) (v s * v u) := by rw [map_mul, map_mul]
      _ ≤ c * max (M * v r) (M * M) := mul_le_mul_of_nonneg_left
          (max_le_max (mul_le_mul_of_nonneg_right hvt (v.nonneg r))
            (mul_le_mul hvs hvu (v.nonneg u) hM0)) (by linarith)
      _ = c * max (M * v r) (M ^ 2) := by ring_nf
  have hcM : 0 ≤ c * M := by nlinarith
  rcases le_max_iff.mp hsq with h1 | h2 <;> nlinarith

lemma iSup_fin3_eq (f : Fin 3 → ℝ) :
    ⨆ i, f i = max (max (f 0) (f 1)) (f 2) :=
  le_antisymm (ciSup_le fun i ↦ by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _)
    (max_le (max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl))
      (Finite.le_ciSup_of_le 2 le_rfl))

lemma iSup_sym2x_le_gen (v : AbsoluteValue K ℝ) {c : ℝ} (hc1 : 1 ≤ c)
    (hadd : ∀ x y : K, v (x + y) ≤ c * max (v x) (v y))
    {W : Affine K} (P Q : W.Point) :
    (⨆ i, v ((P.sym2x Q) i)) ≤ c * ⨆ a : Fin 2 × Fin 2, v (P.xRep a.1 * Q.xRep a.2) := by
  have hle : ∀ a : Fin 2 × Fin 2,
      v (P.xRep a.1 * Q.xRep a.2) ≤ ⨆ b : Fin 2 × Fin 2, v (P.xRep b.1 * Q.xRep b.2) :=
    fun a ↦ Finite.le_ciSup_of_le a le_rfl
  refine ciSup_le fun i ↦ ?_
  fin_cases i
  · change v (P.xRep 0 * Q.xRep 0) ≤ _
    exact le_trans (hle (0, 0)) (le_mul_of_one_le_left (le_trans (v.nonneg _) (hle (0, 0))) hc1)
  · change v (P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0) ≤ _
    exact (hadd _ _).trans (mul_le_mul_of_nonneg_left (max_le (hle (0, 1)) (hle (1, 0))) (by linarith))
  · change v (P.xRep 1 * Q.xRep 1) ≤ _
    exact le_trans (hle (1, 1)) (le_mul_of_one_le_left (le_trans (v.nonneg _) (hle (1, 1))) hc1)

lemma iSup_prod_le_sym2x_gen (v : AbsoluteValue K ℝ) {c : ℝ} (hc1 : 1 ≤ c)
    (hsub : ∀ x y : K, v (x - y) ≤ c * max (v x) (v y))
    {W : Affine K} (P Q : W.Point) :
    (⨆ a : Fin 2 × Fin 2, v (P.xRep a.1 * Q.xRep a.2)) ≤ c * ⨆ i, v ((P.sym2x Q) i) := by
  rw [iSup_fin3_eq]
  set M := max (max (v ((P.sym2x Q) 0)) (v ((P.sym2x Q) 1))) (v ((P.sym2x Q) 2))
  have hM0 : 0 ≤ M := le_trans (v.nonneg _) (le_max_right _ _)
  refine ciSup_le fun ⟨i, j⟩ ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_mul_of_one_le_left hM0 hc1)
  · exact quad_root_le v hc1 hsub (by change (P.xRep 0 * Q.xRep 1) ^ 2 =
      (P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0) * (P.xRep 0 * Q.xRep 1) -
      (P.xRep 0 * Q.xRep 0) * (P.xRep 1 * Q.xRep 1); ring)
  · exact quad_root_le v hc1 hsub (by change (P.xRep 1 * Q.xRep 0) ^ 2 =
      (P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0) * (P.xRep 1 * Q.xRep 0) -
      (P.xRep 0 * Q.xRep 0) * (P.xRep 1 * Q.xRep 1); ring)
  · exact le_trans (le_max_right _ _) (le_mul_of_one_le_left hM0 hc1)

lemma addSubMap_eval_eq (W : WeierstrassCurve K) (s t u : K) :
    (fun i ↦ (addSubMap W i).eval ![s, t, u]) =
      ![s ^ 2 - W.b₄ * s * u - W.b₆ * t * u - W.b₈ * u ^ 2,
        2 * t * s + W.b₂ * s * u + W.b₄ * t * u + W.b₆ * u ^ 2,
        t ^ 2 - 4 * s * u] := by
  ext i; fin_cases i <;> simp [addSubMap, MvPolynomial.eval_X, MvPolynomial.eval_C]

lemma vec3_eq_smul {a b c d e f s : K} (h0 : a = s * d) (h1 : b = s * e) (h2 : c = s * f) :
    (![a, b, c] : Fin 3 → K) = s • ![d, e, f] := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma addSubMap_sym2x [DecidableEq K] [CharZero K] (W : Affine K) [W.IsElliptic] (P Q : W.Point) :
    ∃ c : K, c ≠ 0 ∧ (fun i ↦ (addSubMap W i).eval (P.sym2x Q)) = c • (P + Q).sym2x (P - Q) := by
  cases P with
  | zero =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      change (fun i ↦ (addSubMap W i).eval ((0 : W.Point).sym2x 0)) =
        (1 : K) • ((0 : W.Point) + 0).sym2x (0 - 0)
      rw [Point.sym2x_zero_zero, addSubMap_eval_eq, add_zero, sub_zero, Point.sym2x_zero_zero]
      exact vec3_eq_smul (by ring) (by ring) (by ring)
    | some x y h =>
      refine ⟨1, one_ne_zero, ?_⟩
      change (fun i ↦ (addSubMap W i).eval ((0 : W.Point).sym2x (Point.some x y h))) =
        (1 : K) • ((0 : W.Point) + Point.some x y h).sym2x (0 - Point.some x y h)
      rw [Point.sym2x_zero_some, addSubMap_eval_eq, zero_add, zero_sub, Point.sym2x_neg_right,
        Point.sym2x_some_some]
      exact vec3_eq_smul (by ring) (by ring) (by ring)
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      change (fun i ↦ (addSubMap W i).eval ((Point.some x₁ y₁ h₁).sym2x 0)) =
        (1 : K) • (Point.some x₁ y₁ h₁ + 0).sym2x (Point.some x₁ y₁ h₁ - 0)
      rw [Point.sym2x_some_zero, addSubMap_eval_eq, add_zero, sub_zero, Point.sym2x_some_some]
      exact vec3_eq_smul (by ring) (by ring) (by ring)
    | some x₂ y₂ h₂ =>
      have hEq1 := (W.equation_iff x₁ y₁).mp h₁.1
      have hEq2 := (W.equation_iff x₂ y₂).mp h₂.1
      by_cases hx : x₁ = x₂
      · subst hx
        have hy_or : y₁ = y₂ ∨ y₁ = W.negY x₁ y₂ := by
          have hfac : (y₁ - y₂) * (y₁ - W.negY x₁ y₂) = 0 := by
            simp only [negY]; linear_combination hEq1 - hEq2
          exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp
        have hself : ∀ (y : K) (h : W.Nonsingular x₁ y),
            ∃ c : K, c ≠ 0 ∧
              (fun i ↦ (addSubMap W i).eval ((Point.some x₁ y h).sym2x (Point.some x₁ y h))) =
                c • ((Point.some x₁ y h) + (Point.some x₁ y h)).sym2x ((Point.some x₁ y h) - (Point.some x₁ y h)) := by
          intro y h
          have hEq := (W.equation_iff x₁ y).mp h.1
          rw [sub_self, Point.sym2x_some_some, addSubMap_eval_eq]
          have hF2 : (x₁ + x₁) ^ 2 - 4 * (x₁ * x₁) * 1 = 0 := by ring
          have hF1 : 2 * (x₁ + x₁) * (x₁ * x₁) + W.b₂ * (x₁ * x₁) * 1 + W.b₄ * (x₁ + x₁) * 1 + W.b₆ * 1 ^ 2 =
              (y - W.negY x₁ y) ^ 2 := by
            simp only [b₂, b₄, b₆, negY]; linear_combination -4 * hEq
          by_cases hy : y = W.negY x₁ y
          · rw [Point.add_of_Y_eq rfl hy, Point.sym2x_zero_zero]
            have hne := addSubMap_ne_zero W ((Point.some x₁ y h).sym2x_ne_zero (Point.some x₁ y h))
            rw [Point.sym2x_some_some, addSubMap_eval_eq] at hne
            have hF1' : 2 * (x₁ + x₁) * (x₁ * x₁) + W.b₂ * (x₁ * x₁) * 1 + W.b₄ * (x₁ + x₁) * 1 + W.b₆ * 1 ^ 2 = 0 := by
              rw [hF1, sub_eq_zero.mpr hy, zero_pow two_ne_zero]
            have hF0 : (x₁ * x₁) ^ 2 - W.b₄ * (x₁ * x₁) * 1 - W.b₆ * (x₁ + x₁) * 1 - W.b₈ * 1 ^ 2 ≠ 0 := by
              intro h0; apply hne; ext i; fin_cases i
              · exact h0
              · exact hF1'
              · exact hF2
            exact ⟨_, hF0, vec3_eq_smul (by ring) (by rw [hF1']; ring) (by rw [hF2]; ring)⟩
          · rw [Point.add_of_Y_ne hy, Point.sym2x_some_zero]
            set ψ := y - W.negY x₁ y
            have hψ : ψ = 2 * y + W.a₁ * x₁ + W.a₃ := by simp only [ψ, negY]; ring
            have hψne : ψ ≠ 0 := sub_ne_zero.mpr hy
            refine ⟨ψ ^ 2, pow_ne_zero 2 hψne, vec3_eq_smul ?_ (by rw [hF1]; ring) (by rw [hF2]; ring)⟩
            rw [slope_of_Y_ne rfl hy]; simp only [addX]
            have hmul : ψ ^ 2 * (((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y) / ψ) ^ 2 +
                W.a₁ * ((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y) / ψ) - W.a₂ - x₁ - x₁) =
                (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y) ^ 2 +
                W.a₁ * ψ * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y) - (W.a₂ + 2 * x₁) * ψ ^ 2 := by
              field_simp [hψne]; ring
            rw [hmul, hψ]; simp only [b₄, b₆, b₈]; linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x₁) * hEq
        rcases hy_or with rfl | hyneg
        · exact hself y₁ h₁
        · have hQ : Point.some x₁ y₂ h₂ = -Point.some x₁ y₁ h₁ := by
            rw [Point.neg_some]; congr 1; simp only [negY] at hyneg ⊢; linear_combination hyneg
          rw [hQ, Point.sym2x_neg_right, sub_neg_eq_add, add_neg_cancel]
          nth_rw 2 [Point.sym2x_comm]
          simpa only [sub_self] using hself y₁ h₁
      · have hxy1 : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := fun h ↦ hx h.1
        have hxy2 : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ (W.negY x₂ y₂)) := fun h ↦ hx h.1
        have hsubPt : Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ =
            Point.some x₁ y₁ h₁ + (-Point.some x₂ y₂ h₂) := sub_eq_add_neg _ _
        rw [Point.sym2x_some_some, addSubMap_eval_eq, Point.add_some hxy1,
          hsubPt, Point.neg_some, Point.add_some hxy2, Point.sym2x_some_some]
        have hxne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        set xp := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)
        set xm := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))
        have hsum : 2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) * 1 + W.b₄ * (x₁ + x₂) * 1 + W.b₆ * 1 ^ 2 =
            (x₁ - x₂) ^ 2 * (xp + xm) := by
          dsimp only [xp, xm]; rw [slope_of_X_ne hx, slope_of_X_ne hx]
          simp only [addX, negY, b₂, b₄, b₆]; field_simp [hxne]; linear_combination -2 * hEq1 - 2 * hEq2
        have hdiff : (x₁ - x₂) ^ 2 * (xp - xm) =
            -(2 * y₁ + W.a₁ * x₁ + W.a₃) * (2 * y₂ + W.a₁ * x₂ + W.a₃) := by
          dsimp only [xp, xm]; rw [slope_of_X_ne hx, slope_of_X_ne hx]
          simp only [addX, negY]; field_simp [hxne]; ring
        have hψ1 : (2 * y₁ + W.a₁ * x₁ + W.a₃) ^ 2 = 4 * x₁ ^ 3 + W.b₂ * x₁ ^ 2 + 2 * W.b₄ * x₁ + W.b₆ := by
          simp only [b₂, b₄, b₆]; linear_combination 4 * hEq1
        have hψ2 : (2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2 = 4 * x₂ ^ 3 + W.b₂ * x₂ ^ 2 + 2 * W.b₄ * x₂ + W.b₆ := by
          simp only [b₂, b₄, b₆]; linear_combination 4 * hEq2
        have hprod : (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) * 1 - W.b₆ * (x₁ + x₂) * 1 - W.b₈ * 1 ^ 2 =
            (x₁ - x₂) ^ 2 * (xp * xm) := by
          apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) (pow_ne_zero 2 hxne))
          have hquad : 4 * (x₁ - x₂) ^ 2 * ((x₁ - x₂) ^ 2 * (xp * xm)) =
              ((x₁ - x₂) ^ 2 * (xp + xm)) ^ 2 - ((x₁ - x₂) ^ 2 * (xp - xm)) ^ 2 := by ring
          rw [hquad, ← hsum, hdiff,
            show (-(2 * y₁ + W.a₁ * x₁ + W.a₃) * (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ 2 =
              (2 * y₁ + W.a₁ * x₁ + W.a₃) ^ 2 * (2 * y₂ + W.a₁ * x₂ + W.a₃) ^ 2 by ring,
            hψ1, hψ2]
          simp only [b₂, b₄, b₆, b₈]; ring
        exact ⟨(x₁ - x₂) ^ 2, pow_ne_zero 2 hxne, vec3_eq_smul hprod hsum (by ring)⟩

variable [AdmissibleAbsValues K]

noncomputable def hPt {W : Affine K} (P : W.Point) : ℝ := logHeight P.xRep

lemma hPt_zero (W : Affine K) : hPt (0 : W.Point) = 0 := by
  simp only [hPt, Point.xRep_zero]
  rw [show (![1, 0] : Fin 2 → K) = ![0, 1] ∘ Equiv.swap 0 1 by ext i; fin_cases i <;> simp,
    logHeight_comp_equiv, ← logHeight₁_eq_logHeight, logHeight₁_zero]

lemma mulHeight_le_two_pow_mul {ι ι' : Type*} [Finite ι] [Finite ι']
    {x : ι → K} (hx : x ≠ 0) {y : ι' → K} (hy : y ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ i, v (x i)) ≤ 2 * ⨆ j, v (y j))
    (hnonarch : ∀ v : nonarchAbsVal (K := K), (⨆ i, v.val (x i)) ≤ ⨆ j, v.val (y j)) :
    mulHeight x ≤ (2 : ℝ) ^ totalWeight K * mulHeight y := by
  rw [mulHeight_eq hx, mulHeight_eq hy, ← mul_assoc]
  gcongr
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
  · exact mul_nonneg (by positivity) (Multiset.prod_map_nonneg fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
  · rw [← Multiset.prod_replicate, totalWeight, ← Multiset.map_const', ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) harch
  · exact finprod_le_finprod (by fun_prop) (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _) (by fun_prop) hnonarch

lemma abs_logHeight_sym2x_sub {W : Affine K} (P Q : W.Point) :
    |logHeight (P.sym2x Q) - (hPt P + hPt Q)| ≤ totalWeight K * Real.log 2 := by
  let z : Fin 2 × Fin 2 → K := fun a ↦ P.xRep a.1 * Q.xRep a.2
  have hz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp P.xRep_ne_zero
    obtain ⟨j, hj⟩ := Function.ne_iff.mp Q.xRep_ne_zero
    exact Function.ne_iff.mpr ⟨(i, j), mul_ne_zero hi hj⟩
  have h2a : ∀ v : AbsoluteValue K ℝ, ∀ x y : K, v (x + y) ≤ 2 * max (v x) (v y) := fun v x y ↦
    (v.add_le x y).trans (by linarith [le_max_left (v x) (v y), le_max_right (v x) (v y)])
  have h2s : ∀ v : AbsoluteValue K ℝ, ∀ x y : K, v (x - y) ≤ 2 * max (v x) (v y) := fun v x y ↦ by
    rw [sub_eq_add_neg]; simpa [v.map_neg] using h2a v x (-y)
  have h1s : ∀ {v : AbsoluteValue K ℝ}, IsNonarchimedean v → ∀ x y : K, v (x - y) ≤ 1 * max (v x) (v y) :=
    fun {v} hv x y ↦ by rw [one_mul, sub_eq_add_neg]; simpa [v.map_neg] using hv x (-y)
  have h1 : mulHeight (P.sym2x Q) ≤ (2 : ℝ) ^ totalWeight K * mulHeight z :=
    mulHeight_le_two_pow_mul (P.sym2x_ne_zero Q) hz
      (fun v _ ↦ iSup_sym2x_le_gen v (by norm_num) (h2a v) P Q)
      (fun v ↦ by simpa only [one_mul] using iSup_sym2x_le_gen v.val le_rfl (fun x y ↦ by rw [one_mul]; exact isNonarchimedean _ v.prop x y) P Q)
  have h2 : mulHeight z ≤ (2 : ℝ) ^ totalWeight K * mulHeight (P.sym2x Q) :=
    mulHeight_le_two_pow_mul hz (P.sym2x_ne_zero Q)
      (fun v _ ↦ iSup_prod_le_sym2x_gen v (by norm_num) (h2s v) P Q)
      (fun v ↦ by simpa only [one_mul] using iSup_prod_le_sym2x_gen v.val le_rfl (h1s (isNonarchimedean _ v.prop)) P Q)
  have hlog : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≤ (2 : ℝ) ^ totalWeight K * b →
      Real.log a ≤ totalWeight K * Real.log 2 + Real.log b := fun {a b} ha hb hle ↦ by
    calc Real.log a ≤ Real.log ((2 : ℝ) ^ totalWeight K * b) := Real.log_le_log ha hle
      _ = totalWeight K * Real.log 2 + Real.log b := by rw [Real.log_mul (by positivity) hb.ne', Real.log_pow]
  have hlogz : logHeight z = hPt P + hPt Q := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  rw [← hlogz, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, abs_le]
  constructor <;> linarith [hlog (mulHeight_pos (P.sym2x Q)) (mulHeight_pos z) h1,
    hlog (mulHeight_pos z) (mulHeight_pos (P.sym2x Q)) h2]

theorem approx_parallelogram [DecidableEq K] [CharZero K] (W : Affine K) [W.IsElliptic] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : W.Point, |hPt (P + Q) + hPt (P - Q) - 2 * hPt P - 2 * hPt Q| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  set C₁ : ℝ := totalWeight K * Real.log 2
  refine ⟨max 0 (C₀ + 3 * C₁), le_max_left _ _, fun P Q ↦ ?_⟩
  obtain ⟨c, hc, hmap⟩ := addSubMap_sym2x W P Q
  have ha := hC₀ (P.sym2x Q)
  rw [hmap, logHeight_smul_eq_logHeight _ hc] at ha
  have hb := abs_logHeight_sym2x_sub P Q
  have hc' := abs_logHeight_sym2x_sub (P + Q) (P - Q)
  rw [abs_le] at ha hb hc' ⊢
  refine ⟨?_, ?_⟩ <;> linarith [le_max_right (0 : ℝ) (C₀ + 3 * C₁)]

end Heights

section NorthcottAndDescent

lemma finite_points_of_xRep_image {K : Type*} [Field K] (W : Affine K) {T : Set W.Point}
    (hImg : (Point.xRep '' T).Finite) : T.Finite := by
  refine (hImg.biUnion (t := fun v ↦ {P : W.Point | P.xRep = v}) fun v _ ↦ ?_).subset
    fun P hP ↦ Set.mem_biUnion ⟨P, hP, rfl⟩ rfl
  by_cases hne : ({P : W.Point | P.xRep = v}).Nonempty
  · obtain ⟨P₀, hP₀v⟩ := hne
    refine (Set.Finite.insert P₀ (Set.finite_singleton (-P₀))).subset fun P hPv ↦ ?_
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      Point.eq_or_eq_neg_of_xRep_eq_xRep (hPv.trans hP₀v.symm)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

lemma northcott_hPt {K : Type*} [Field K] [NumberField K] (W : Affine K) (B : ℝ) :
    {P : W.Point | hPt P ≤ B}.Finite :=
  finite_points_of_xRep_image W <|
    ((Set.finite_singleton (![1, 0] : Fin 2 → K)).union
      ((NumberField.finite_setOfPred_logHeight₁_le K B).image (fun x ↦ ![x, 1]))).subset <| by
      rintro _ ⟨P, hP, rfl⟩
      cases P with
      | zero => exact Or.inl rfl
      | some x y h =>
        exact Or.inr ⟨x, by simpa only [Set.mem_ofPred_eq, hPt, Point.xRep_some, logHeight₁_eq_logHeight] using hP,
          Point.xRep_some h⟩

abbrev DoubleSubgroup (G : Type*) [AddCommGroup G] : AddSubgroup G :=
  (nsmulAddMonoidHom 2 : G →+ G).range

theorem module_finite_of_finite_quot_two
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (hfin : Finite (E.Point ⧸ DoubleSubgroup E.Point)) :
    Module.Finite ℤ E.Point := by
  classical
  let _ : Fintype (E.Point ⧸ DoubleSubgroup E.Point) := Fintype.ofFinite _
  obtain ⟨C, _, hpar⟩ := approx_parallelogram E
  let R : Finset E.Point := (Finset.univ : Finset (E.Point ⧸ DoubleSubgroup E.Point)).image Quotient.out
  let M : ℝ := R.sup' (Finset.univ_nonempty.image _) hPt
  let S : Set E.Point := {P : E.Point | hPt P ≤ M + C}
  have hSfin : S.Finite := northcott_hPt E (M + C)
  let G : AddSubgroup E.Point := AddSubgroup.closure ((R : Set E.Point) ∪ S)
  have hGtop : ∀ P : E.Point, P ∈ G := by
    intro P
    have hlt_fin : ∀ Q : E.Point, {X : E.Point | hPt X < hPt Q}.Finite := fun Q ↦
      (northcott_hPt E (hPt Q)).subset fun X (hX : hPt X < hPt Q) ↦ le_of_lt hX
    suffices ∀ n : ℕ, ∀ Q : E.Point, Nat.card {X : E.Point | hPt X < hPt Q} = n → Q ∈ G from this _ P rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Q hn
      by_cases hQ : hPt Q ≤ M + C
      · exact AddSubgroup.subset_closure (Or.inr hQ)
      · push Not at hQ
        set q := (QuotientAddGroup.mk Q : E.Point ⧸ DoubleSubgroup E.Point)
        set r := q.out
        have hrR : r ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ q)
        have hhr : hPt r ≤ M := Finset.le_sup' hPt hrR
        obtain ⟨W, h2W⟩ : Q - r ∈ DoubleSubgroup E.Point := by
          rw [← QuotientAddGroup.eq_iff_sub_mem]; exact (Quotient.out_eq q).symm
        have hpar1 := (abs_le.mp (hpar Q r)).2
        have hpar2 := (abs_le.mp (hpar W W)).1
        have h2W' : W + W = Q - r := by simpa [two_nsmul] using h2W
        rw [sub_self, hPt_zero, h2W'] at hpar2
        have hQlt : hPt W < hPt Q := by
          have hnn : 0 ≤ hPt (Q + r) := logHeight_nonneg _; linarith
        have hsub_set : {X : E.Point | hPt X < hPt W} ⊂ {X : E.Point | hPt X < hPt Q} := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨fun X hX ↦ lt_trans hX hQlt, fun heq ↦ ?_⟩
          have hW : W ∈ {X : E.Point | hPt X < hPt Q} := hQlt
          rw [← heq] at hW; exact lt_irrefl _ (show hPt W < hPt W from hW)
        have hWG : W ∈ G := ih _ (hn ▸ Set.Finite.card_lt_card (hlt_fin Q) hsub_set) W rfl
        have hQeq : Q = r + (W + W) := by rw [h2W']; abel
        rw [hQeq]; exact G.add_mem (AddSubgroup.subset_closure (Or.inl hrR)) (G.add_mem hWG hWG)
  exact Module.Finite.iff_addGroup_fg.mpr ⟨R ∪ hSfin.toFinset, by
    rw [Finset.coe_union, Set.Finite.coe_toFinset]; exact eq_top_iff.mpr fun P _ ↦ hGtop P⟩

end NorthcottAndDescent

section FiniteSelmer

abbrev SquareQuot (F : Type*) [Field F] :=
  Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range

lemma finite_units_mod_sq (L : Type*) [Field L] [NumberField L] :
    Finite ((𝓞 L)ˣ ⧸ (powMonoidHom 2 : (𝓞 L)ˣ →* (𝓞 L)ˣ).range) := by
  let f : NumberField.Units.torsion L × (Fin (NumberField.Units.rank L) → Fin 2) →
      (𝓞 L)ˣ ⧸ (powMonoidHom 2 : (𝓞 L)ˣ →* (𝓞 L)ˣ).range :=
    fun ⟨ζ, e⟩ ↦ QuotientGroup.mk (ζ.1 * ∏ i, NumberField.Units.fundSystem L i ^ (e i : ℕ))
  refine Finite.of_surjective f fun q ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H u =>
    obtain ⟨⟨ζ, c⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod L u
    let e : Fin (NumberField.Units.rank L) → Fin 2 := fun i ↦ ⟨(c i % 2).toNat, by omega⟩
    refine ⟨⟨ζ, e⟩, ?_⟩
    dsimp only [f]; rw [QuotientGroup.eq]
    refine ⟨∏ i, NumberField.Units.fundSystem L i ^ (c i / 2), ?_⟩
    rw [powMonoidHom_apply, eq_inv_mul_iff_mul_eq, hu, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast (NumberField.Units.fundSystem L i),
      ← zpow_natCast (NumberField.Units.fundSystem L i ^ (c i / 2)), ← zpow_mul, ← zpow_add]
    congr 1
    have hmod : ((e i : ℕ) : ℤ) = c i % 2 := Int.toNat_of_nonneg (Int.emod_nonneg (c i) (by norm_num))
    dsimp only; omega

lemma exists_integral_sq_ideal_of_mem_selmer_empty (L : Type*) [Field L] [NumberField L]
    (q : selmerGroup (R := 𝓞 L) (K := L) (S := ∅) (n := 2)) :
    ∃ (c : 𝓞 L) (hc : c ≠ 0) (I : nonZeroDivisors (Ideal (𝓞 L))),
      (q : SquareQuot L) =
        QuotientGroup.mk (Units.mk0 (algebraMap (𝓞 L) L c)
          ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr hc)) ∧
      span {c} = (I : Ideal (𝓞 L)) ^ 2 := by
  set φ := algebraMap (𝓞 L) L
  have hφ := IsFractionRing.injective (𝓞 L) L
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (q : SquareQuot L)
  obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) (u : L)
  have hd0 : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  have hdL : φ d ≠ 0 := (map_ne_zero_iff _ hφ).mpr hd0
  have ha0 : a ≠ 0 := fun h0 ↦ mul_ne_zero u.ne_zero hdL (by simp [h0] at had)
  let c : 𝓞 L := a * d
  have hc0 : c ≠ 0 := mul_ne_zero ha0 hd0
  have hcL : φ c ≠ 0 := (map_ne_zero_iff _ hφ).mpr hc0
  have hqeq : (q : SquareQuot L) = QuotientGroup.mk (Units.mk0 (φ c) hcL) := by
    rw [← hu, QuotientGroup.eq]
    refine ⟨Units.mk0 (φ d) hdL, Units.ext ?_⟩
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0, c, map_mul, φ]
    dsimp only at had; rw [← had]; field_simp [u.ne_zero]
  have hsp0 : span ({c} : Set (𝓞 L)) ≠ 0 := mt span_singleton_eq_bot.mp hc0
  let s := UniqueFactorizationMonoid.normalizedFactors (span ({c} : Set (𝓞 L)))
  have heven : ∀ p ∈ s, 2 ∣ s.count p := fun p hp ↦ by
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
    let v : HeightOneSpectrum (𝓞 L) := ⟨p, isPrime_of_prime hirr.prime, hirr.ne_zero⟩
    have hv1 : v.valuationOfNeZeroMod 2 (QuotientGroup.mk (Units.mk0 (φ c) hcL)) = 1 :=
      hqeq ▸ q.2 v (Set.notMem_empty v)
    have hker : QuotientAddGroup.mk (s := AddSubgroup.zmultiples (2 : ℤ))
        (Multiplicative.toAdd (v.valuationOfNeZero (Units.mk0 (φ c) hcL))) = 0 :=
      (Int.quotientZMultiplesNatEquivZMod 2).injective (by rw [map_zero]; exact hv1)
    rw [QuotientAddGroup.eq_zero_iff] at hker
    obtain ⟨k, hk⟩ := hker
    have hval_eq : WithZero.coe (v.valuationOfNeZero (Units.mk0 (φ c) hcL)) =
        WithZero.exp (-(multiplicity v.asIdeal (span {c}) : ℤ)) := by
      rw [v.valuationOfNeZero_eq, Units.val_mk0, v.valuation_of_algebraMap,
        v.intValuation_eq_exp_neg_multiplicity hc0]
    have htoAdd : Multiplicative.toAdd (v.valuationOfNeZero (Units.mk0 (φ c) hcL)) =
        -(multiplicity v.asIdeal (span {c}) : ℤ) := by rw [WithZero.coe_inj.mp hval_eq]; rfl
    have hdivN : 2 ∣ multiplicity v.asIdeal (span {c}) := ⟨(-k).toNat, by
      have : (2 : ℤ) * k = -(multiplicity v.asIdeal (span {c}) : ℤ) := by
        simpa [htoAdd, zsmul_eq_mul, mul_comm] using hk
      omega⟩
    rwa [← HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hsp0] at hdivN
  classical
  let I : Ideal (𝓞 L) := ∏ p ∈ s.toFinset, p ^ (s.count p / 2)
  have hI2 : span {c} = I ^ 2 := by
    rw [← associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hsp0),
      Finset.prod_multiset_count s, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p hp ↦ by
      rw [← pow_mul, Nat.div_mul_cancel (heven p (Multiset.mem_toFinset.mp hp))]
  exact ⟨c, hc0, ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦ hsp0 (by rwa [h0, zero_pow two_ne_zero] at hI2)⟩,
    hqeq, hI2⟩

lemma finite_selmerGroup_empty (L : Type*) [Field L] [NumberField L] :
    Finite (selmerGroup (R := 𝓞 L) (K := L) (S := ∅) (n := 2)) := by
  classical
  set φ := algebraMap (𝓞 L) L
  have hφ := IsFractionRing.injective (𝓞 L) L
  let S0 := selmerGroup (R := 𝓞 L) (K := L) (S := ∅) (n := 2)
  let cOf : S0 → 𝓞 L := fun q ↦ (exists_integral_sq_ideal_of_mem_selmer_empty L q).choose
  let hcOf : ∀ q, cOf q ≠ 0 := fun q ↦ (exists_integral_sq_ideal_of_mem_selmer_empty L q).choose_spec.choose
  let IOf : S0 → nonZeroDivisors (Ideal (𝓞 L)) :=
    fun q ↦ (exists_integral_sq_ideal_of_mem_selmer_empty L q).choose_spec.choose_spec.choose
  have hspec : ∀ q : S0, (q : SquareQuot L) =
      QuotientGroup.mk (Units.mk0 (φ (cOf q)) ((map_ne_zero_iff _ hφ).mpr (hcOf q))) ∧
      span {cOf q} = (IOf q : Ideal (𝓞 L)) ^ 2 :=
    fun q ↦ (exists_integral_sq_ideal_of_mem_selmer_empty L q).choose_spec.choose_spec.choose_spec
  let Φ : S0 → ClassGroup (𝓞 L) := fun q ↦ ClassGroup.mk0 (IOf q)
  have : Finite ((𝓞 L)ˣ ⧸ (powMonoidHom 2 : (𝓞 L)ˣ →* (𝓞 L)ˣ).range) := finite_units_mod_sq L
  have hfiber : ∀ cl : ClassGroup (𝓞 L), ({q | Φ q = cl}).Finite := fun cl ↦ by
    by_cases hne : ({q | Φ q = cl}).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      let g : ((𝓞 L)ˣ ⧸ (powMonoidHom 2 : (𝓞 L)ˣ →* (𝓞 L)ˣ).range) → SquareQuot L :=
        fun z ↦ (q₀ : SquareQuot L) *
          QuotientGroup.map _ _ (Units.map (φ : 𝓞 L →* L))
            (by rintro _ ⟨u, rfl⟩; exact ⟨Units.map φ u, by simp⟩) z
      refine ((Set.finite_range g).subset ?_).of_finite_image Subtype.val_injective.injOn
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨x, y, hx0, hy0, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp (hq.trans hq₀.symm)
      have hsp_eq : span {x ^ 2 * cOf q} = span {y ^ 2 * cOf q₀} := by
        rw [← span_singleton_mul_span_singleton, ← span_singleton_mul_span_singleton,
          ← span_singleton_pow, ← span_singleton_pow, (hspec q).2, (hspec q₀).2, ← mul_pow, ← mul_pow, hxy]
      obtain ⟨ε, hε⟩ := span_singleton_eq_span_singleton.mp hsp_eq.symm
      refine ⟨QuotientGroup.mk' _ ε, ?_⟩
      dsimp only [g]
      rw [QuotientGroup.map_mk', (hspec q).1, (hspec q₀).1, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have hxL : φ x ≠ 0 := (map_ne_zero_iff _ hφ).mpr hx0
      have hyL : φ y ≠ 0 := (map_ne_zero_iff _ hφ).mpr hy0
      refine ⟨Units.mk0 (φ y / φ x) (div_ne_zero hyL hxL), Units.ext ?_⟩
      simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_mk0, Units.coe_map, MonoidHom.coe_coe]
      have hεL := congrArg φ hε; simp only [map_mul, map_pow] at hεL
      have hc₀L : φ (cOf q₀) ≠ 0 := (map_ne_zero_iff _ hφ).mpr (hcOf q₀)
      have hεne : φ (ε : 𝓞 L) ≠ 0 := (map_ne_zero_iff _ hφ).mpr ε.ne_zero
      field_simp
      linear_combination hεL
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
  exact Set.finite_univ_iff.mp <| ((Set.finite_univ (α := ClassGroup (𝓞 L))).biUnion
    (t := fun cl ↦ {q | Φ q = cl}) fun cl _ ↦ hfiber cl).subset fun q _ ↦
      Set.mem_biUnion (Set.mem_univ (Φ q)) rfl

lemma finite_of_monoidHom {G H : Type*} [Group G] [Group H]
    (f : G →* H) [Finite H] [Finite f.ker] : Finite G := by
  classical
  refine Finite.of_surjective (fun p : f.range × f.ker ↦ p.1.2.choose * p.2.1) fun g ↦ ?_
  let h : f.range := ⟨f g, g, rfl⟩
  exact ⟨⟨h, ⟨(h.2.choose)⁻¹ * g, by simp [MonoidHom.mem_ker, h.2.choose_spec, h]⟩⟩, by simp⟩

lemma finite_of_addMonoidHom {G H : Type*} [AddGroup G] [AddGroup H]
    (f : G →+ H) [Finite H] [Finite f.ker] : Finite G := by
  classical
  refine Finite.of_surjective (fun p : f.range × f.ker ↦ p.1.2.choose + p.2.1) fun g ↦ ?_
  let h : f.range := ⟨f g, g, rfl⟩
  exact ⟨⟨h, ⟨-h.2.choose + g, by simp [AddMonoidHom.mem_ker, h.2.choose_spec, h]⟩⟩, by simp⟩

theorem finite_selmerGroup (L : Type*) [Field L] [NumberField L]
    (S : Set (HeightOneSpectrum (𝓞 L))) (hS : S.Finite) :
    Finite (selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2)) := by
  let _ : Finite S := hS.to_subtype
  have hker_fin : Finite (selmerGroup.valuation (R := 𝓞 L) (K := L) (S := S) (n := 2)).ker := by
    have : Finite (selmerGroup (R := 𝓞 L) (K := L) (S := ∅) (n := 2)) := finite_selmerGroup_empty L
    refine Finite.of_injective
      (f := fun x : (selmerGroup.valuation (R := 𝓞 L) (K := L) (S := S) (n := 2)).ker ↦
        (⟨x.1.1, fun v _ ↦ by
          by_cases hv : v ∈ S
          · exact congrFun x.2 ⟨v, hv⟩
          · exact x.1.2 v hv⟩ : selmerGroup (R := 𝓞 L) (K := L) (S := ∅) (n := 2)))
      fun _ _ hxy ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
  exact finite_of_monoidHom (selmerGroup.valuation (R := 𝓞 L) (K := L) (S := S) (n := 2))

end FiniteSelmer

section TwoDescent

variable {F : Type*} [Field F]

def vcX (C : VariableChange F) (x : F) : F := (C.u : F) ^ 2 * x + C.r
def vcY (C : VariableChange F) (x y : F) : F := (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t

lemma vc_equation_iff (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    W.toAffine.Equation (vcX C x) (vcY C x y) ↔ (C • W).toAffine.Equation x y := by
  rw [equation_iff', equation_iff']
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hrel :
      (vcY C x y ^ 2 + W.a₁ * vcX C x * vcY C x y + W.a₃ * vcY C x y -
        (vcX C x ^ 3 + W.a₂ * vcX C x ^ 2 + W.a₄ * vcX C x + W.a₆)) =
      (C.u : F) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [vcX, vcY, variableChange_def, Units.val_inv_eq_inv_val]; field_simp [hu]; ring
  change _ = 0 ↔ _ = 0; rw [hrel, mul_eq_zero, or_iff_right (pow_ne_zero 6 hu)]

lemma vc_nonsingular_iff (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) (x y : F) :
    W.toAffine.Nonsingular (vcX C x) (vcY C x y) ↔ (C • W).toAffine.Nonsingular x y := by
  have : (C • W).IsElliptic := inferInstance
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular]; exact vc_equation_iff W C x y

lemma vc_negY (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    W.toAffine.negY (vcX C x) (vcY C x y) = vcY C x ((C • W).toAffine.negY x y) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [vcX, vcY, negY, variableChange_def, Units.val_inv_eq_inv_val]; field_simp [hu]; ring

lemma vc_slope [DecidableEq F] (W : WeierstrassCurve F) (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) (vcY C x₂ y₂) =
    (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl : y₁ = y₂ := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hy' : vcY C x₁ y₁ ≠ W.toAffine.negY (vcX C x₁) (vcY C x₁ y₁) := fun heq ↦ hy <| by
      rw [vc_negY] at heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) = 0 by
        simp only [vcY] at heq; linear_combination heq)).resolve_left (pow_ne_zero 3 hu))
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy]
    have hden : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hden_rel : vcY C x₁ y₁ - W.toAffine.negY (vcX C x₁) (vcY C x₁ y₁) =
        (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by rw [vc_negY]; simp only [vcY]; ring
    have hnum_rel : (3 * vcX C x₁ ^ 2 + 2 * W.a₂ * vcX C x₁ + W.a₄ - W.a₁ * vcY C x₁ y₁) =
        (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
          C.s * ((C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁)) := by
      simp only [vcX, vcY, negY, variableChange_def, Units.val_inv_eq_inv_val]; field_simp [hu]; ring
    rw [hden_rel]
    change (3 * vcX C x₁ ^ 2 + 2 * W.a₂ * vcX C x₁ + W.a₄ - W.a₁ * vcY C x₁ y₁) / _ = _
    rw [hnum_rel]; field_simp [hu, hden]
  · have hx' : vcX C x₁ ≠ vcX C x₂ := fun heq ↦ hx <| sub_eq_zero.mp ((mul_eq_zero.mp
      (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [vcX] at heq; linear_combination heq)).resolve_left (pow_ne_zero 2 hu))
    rw [slope_of_X_ne hx', slope_of_X_ne hx]
    have hsub := sub_ne_zero.mpr hx; have hsub' := sub_ne_zero.mpr hx'
    simp only [vcX, vcY] at hsub' ⊢; field_simp [hsub, hsub']; ring

lemma vc_addX (W : WeierstrassCurve F) (C : VariableChange F) (x₁ x₂ ℓ : F) :
    W.toAffine.addX (vcX C x₁) (vcX C x₂) ((C.u : F) * ℓ + C.s) =
    vcX C ((C • W).toAffine.addX x₁ x₂ ℓ) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [vcX, addX, variableChange_def, Units.val_inv_eq_inv_val]; field_simp [hu]; ring

lemma vc_addY (W : WeierstrassCurve F) (C : VariableChange F) (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) ((C.u : F) * ℓ + C.s) =
    vcY C ((C • W).toAffine.addX x₁ x₂ ℓ) ((C • W).toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [addY, negAddY]; rw [vc_addX]
  have hneg : ((C.u : F) * ℓ + C.s) * (vcX C ((C • W).toAffine.addX x₁ x₂ ℓ) - vcX C x₁) + vcY C x₁ y₁ =
      vcY C ((C • W).toAffine.addX x₁ x₂ ℓ) (ℓ * ((C • W).toAffine.addX x₁ x₂ ℓ - x₁) + y₁) := by
    simp only [vcX, vcY]; ring
  rw [hneg, vc_negY]

noncomputable def variableChangeAddEquiv [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) : (C • W).toAffine.Point ≃+ W.toAffine.Point where
  toFun P := match P with
    | 0 => 0
    | Point.some x y h => Point.some (vcX C x) (vcY C x y) ((vc_nonsingular_iff W C x y).mpr h)
  invFun Q := match Q with
    | 0 => 0
    | Point.some x y h =>
      Point.some ((C.u : F)⁻¹ ^ 2 * (x - C.r)) ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))
        ((vc_nonsingular_iff W C _ _).mp (by
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          convert h using 1 <;> (simp only [vcX, vcY]; field_simp [hu]; ring)))
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      simp only [Point.some.injEq, vcX, vcY]; constructor <;> (field_simp [hu]; ring)
  right_inv Q := by
    cases Q with
    | zero => rfl
    | some x y h =>
      have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      simp only [Point.some.injEq, vcX, vcY]; constructor <;> (field_simp [hu]; ring)
  map_add' P Q := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero =>
      have h0 : (Point.zero : (C • W).toAffine.Point) + Q = Q := zero_add Q
      rw [h0]; change _ = (0 : W.toAffine.Point) + _; rw [zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        have h0 : Point.some x₁ y₁ h₁ + (Point.zero : (C • W).toAffine.Point) = Point.some x₁ y₁ h₁ := add_zero _
        rw [h0]; change _ = _ + (0 : W.toAffine.Point); rw [add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
        · rw [Point.add_of_Y_eq hxy.1 hxy.2]
          exact (Point.add_of_Y_eq (by rw [hxy.1]) (by rw [vc_negY, hxy.1, hxy.2])).symm
        · have hxy' : ¬(vcX C x₁ = vcX C x₂ ∧ vcY C x₁ y₁ = W.toAffine.negY (vcX C x₂) (vcY C x₂ y₂)) := by
            rintro ⟨hx', hy'⟩; apply hxy
            have hx : x₁ = x₂ := sub_eq_zero.mp ((mul_eq_zero.mp (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by
              simp only [vcX] at hx'; linear_combination hx')).resolve_left (pow_ne_zero 2 hu))
            rw [vc_negY, hx] at hy'
            exact ⟨hx, sub_eq_zero.mp ((mul_eq_zero.mp (show (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₂ y₂) = 0 by
              simp only [vcY] at hy'; linear_combination hy')).resolve_left (pow_ne_zero 3 hu))⟩
          rw [Point.add_some hxy, Point.add_some hxy']
          simp only [Point.some.injEq]
          rw [vc_slope W C h₁.1 h₂.1 hxy, vc_addX, vc_addY]; exact ⟨rfl, rfl⟩

def eqPointAddEquiv [DecidableEq F] {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point := by subst h; exact AddEquiv.refl _

lemma sq_mk_eq_one (u : Fˣ) : (QuotientGroup.mk (u ^ 2) : SquareQuot F) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩

lemma mul_self_eq_one_sq (z : SquareQuot F) : z * z = 1 := by
  induction z using QuotientGroup.induction_on with
  | H u => rw [← QuotientGroup.mk_mul, ← sq]; exact sq_mk_eq_one u

lemma sq_mul_one (x : SquareQuot F) : x * 1 = x := by
  induction x using QuotientGroup.induction_on with
  | H u => change QuotientGroup.mk u * QuotientGroup.mk 1 = _; rw [← QuotientGroup.mk_mul, mul_one]

lemma sq_one_mul (x : SquareQuot F) : 1 * x = x := by
  induction x using QuotientGroup.induction_on with
  | H u => change QuotientGroup.mk 1 * QuotientGroup.mk u = _; rw [← QuotientGroup.mk_mul, one_mul]

lemma sq_mul_comm (x y : SquareQuot F) : x * y = y * x := by
  induction x using QuotientGroup.induction_on with
  | H u => induction y using QuotientGroup.induction_on with
    | H v => rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm]

lemma eq_of_mul_eq_one_sq {x y : SquareQuot F} (h : x * y = 1) : x = y := by
  have h1 := (mul_assoc x y y).symm
  rw [mul_self_eq_one_sq, sq_mul_one, h, sq_one_mul] at h1; exact h1

lemma mk_eq_one_iff_sq (u : Fˣ) :
    (QuotientGroup.mk u : SquareQuot F) = 1 ↔ ∃ s : F, s ^ 2 = (u : F) := by
  rw [QuotientGroup.eq_one_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, by simpa [powMonoidHom_apply] using congrArg Units.val hw⟩,
    fun ⟨s, hs⟩ ↦ ⟨Units.mk0 s (fun h0 ↦ u.ne_zero (by rw [← hs, h0, zero_pow two_ne_zero])),
      Units.ext (by simpa [powMonoidHom_apply] using hs)⟩⟩

def factoredCurve (e₁ e₂ e₃ : F) : Affine F :=
  ⟨0, -(e₁ + e₂ + e₃), 0, e₁ * e₂ + e₂ * e₃ + e₃ * e₁, -(e₁ * e₂ * e₃)⟩

lemma factoredCurve_equation_iff (e₁ e₂ e₃ x y : F) :
    (factoredCurve e₁ e₂ e₃).Equation x y ↔ y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
  rw [equation_iff]; simp only [factoredCurve]; constructor <;> (intro h; linear_combination h)

lemma factoredCurve_swap12 (e₁ e₂ e₃ : F) : factoredCurve e₁ e₂ e₃ = factoredCurve e₂ e₁ e₃ := by
  ext <;> simp only [factoredCurve] <;> ring

noncomputable def descentFun [DecidableEq F] {e a b : F} (hea : e ≠ a) (heb : e ≠ b)
    (P : (factoredCurve e a b).Point) : SquareQuot F :=
  match P with
  | 0 => 1
  | Point.some x _ _ =>
    if hx : x = e then
      QuotientGroup.mk (Units.mk0 ((e - a) * (e - b)) (mul_ne_zero (sub_ne_zero.mpr hea) (sub_ne_zero.mpr heb)))
    else QuotientGroup.mk (Units.mk0 (x - e) (sub_ne_zero.mpr hx))

lemma descentFun_add_left_root [DecidableEq F] {e a b : F} (hea : e ≠ a) (heb : e ≠ b)
    {y₁ x₂ y₂ : F} (h₁ : (factoredCurve e a b).Nonsingular e y₁)
    (h₂ : (factoredCurve e a b).Nonsingular x₂ y₂) (hx₂ : x₂ ≠ e) :
    descentFun hea heb (Point.some e y₁ h₁ + Point.some x₂ y₂ h₂) =
      descentFun hea heb (Point.some e y₁ h₁) * descentFun hea heb (Point.some x₂ y₂ h₂) := by
  have hxy : ¬(e = x₂ ∧ y₁ = (factoredCurve e a b).negY x₂ y₂) := fun h ↦ hx₂ h.1.symm
  rw [Point.add_some hxy]
  set x₃ := (factoredCurve e a b).addX e x₂ ((factoredCurve e a b).slope e x₂ y₁ y₂)
  have hprod : (x₃ - e) * (x₂ - e) = (e - a) * (e - b) := by
    have hy₁0 : y₁ = 0 := sq_eq_zero_iff.mp (by simpa using (factoredCurve_equation_iff e a b e y₁).mp h₁.1)
    have hy₂ := (factoredCurve_equation_iff e a b x₂ y₂).mp h₂.1
    dsimp only [x₃]; rw [slope_of_X_ne hx₂.symm, hy₁0]
    simp only [addX, factoredCurve, zero_sub, zero_mul, add_zero, sub_neg_eq_add]
    have hsq : (-y₂ / (e - x₂)) ^ 2 = (x₂ - a) * (x₂ - b) / (x₂ - e) := by
      rw [div_pow, neg_sq, hy₂]; field_simp [sub_ne_zero.mpr hx₂.symm, sub_ne_zero.mpr hx₂]; ring
    rw [hsq]; field_simp [sub_ne_zero.mpr hx₂]; ring
  have hprod_ne : (e - a) * (e - b) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hea) (sub_ne_zero.mpr heb)
  have hx₃ : x₃ ≠ e := fun h0 ↦ hprod_ne (by rw [← hprod, h0, sub_self, zero_mul])
  dsimp only [descentFun]; rw [dif_neg hx₃, dif_pos rfl, dif_neg hx₂]
  apply eq_of_mul_eq_one_sq; rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  have hu : Units.mk0 (x₃ - e) (sub_ne_zero.mpr hx₃) *
      (Units.mk0 ((e - a) * (e - b)) hprod_ne * Units.mk0 (x₂ - e) (sub_ne_zero.mpr hx₂)) =
      (Units.mk0 ((e - a) * (e - b)) hprod_ne) ^ 2 := by
    ext; simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
    linear_combination ((e - a) * (e - b)) * hprod
  rw [hu]; exact sq_mk_eq_one _

lemma descentFun_add [DecidableEq F] {e a b : F} (hea : e ≠ a) (heb : e ≠ b)
    (P Q : (factoredCurve e a b).Point) :
    descentFun hea heb (P + Q) = descentFun hea heb P * descentFun hea heb Q := by
  cases P with
  | zero => change descentFun hea heb (0 + Q) = 1 * _; rw [zero_add, sq_one_mul]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => change descentFun hea heb (Point.some x₁ y₁ h₁ + 0) = _ * 1; rw [add_zero, sq_mul_one]
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = (factoredCurve e a b).negY x₂ y₂
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        have hsame : descentFun hea heb (Point.some x₁ y₁ h₁) =
            descentFun hea heb (Point.some x₂ y₂ h₂) := by cases hxy.1; rfl
        rw [hsame, mul_self_eq_one_sq]; rfl
      · by_cases hx₁ : x₁ = e
        · subst x₁
          have hx₂ : x₂ ≠ e := fun hx₂ ↦ by
            subst x₂; apply hxy; refine ⟨rfl, ?_⟩
            have hy₁0 : y₁ = 0 := sq_eq_zero_iff.mp (by simpa using (factoredCurve_equation_iff e a b e y₁).mp h₁.1)
            have hy₂0 : y₂ = 0 := sq_eq_zero_iff.mp (by simpa using (factoredCurve_equation_iff e a b e y₂).mp h₂.1)
            simp [negY, factoredCurve, hy₁0, hy₂0]
          exact descentFun_add_left_root hea heb h₁ h₂ hx₂
        · by_cases hx₂ : x₂ = e
          · subst x₂; rw [add_comm]; exact (descentFun_add_left_root hea heb h₂ h₁ hx₁).trans (sq_mul_comm _ _)
          · rw [Point.add_some hxy]
            set ℓ := (factoredCurve e a b).slope x₁ x₂ y₁ y₂
            set x₃ := (factoredCurve e a b).addX x₁ x₂ ℓ
            by_cases hx₃ : x₃ = e
            · set R : (factoredCurve e a b).Point := Point.some x₃ _ (nonsingular_add h₁ h₂ hxy)
              have hPeq : Point.some x₁ y₁ h₁ = R + (-Point.some x₂ y₂ h₂) := by
                have hsum : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = R := Point.add_some hxy
                rw [← hsum]; abel
              have hR_add : descentFun hea heb (R + (-Point.some x₂ y₂ h₂)) =
                  descentFun hea heb R * descentFun hea heb (-Point.some x₂ y₂ h₂) := by
                have hgen : ∀ (x' y' : F) (hx' : x' = e) (h' : (factoredCurve e a b).Nonsingular x' y'),
                    descentFun hea heb (Point.some x' y' h' + (-Point.some x₂ y₂ h₂)) =
                    descentFun hea heb (Point.some x' y' h') * descentFun hea heb (-Point.some x₂ y₂ h₂) := by
                  intro x' y' hx' h'; subst x'; exact descentFun_add_left_root hea heb h' _ hx₂
                exact hgen x₃ _ hx₃ (nonsingular_add h₁ h₂ hxy)
              have hneg : descentFun hea heb (-Point.some x₂ y₂ h₂) = descentFun hea heb (Point.some x₂ y₂ h₂) := rfl
              rw [← hPeq, hneg] at hR_add
              exact (show descentFun hea heb (Point.some x₁ y₁ h₁) * descentFun hea heb (Point.some x₂ y₂ h₂) =
                descentFun hea heb R by rw [hR_add, mul_assoc, mul_self_eq_one_sq, sq_mul_one]).symm
            · dsimp only [descentFun]; rw [dif_neg hx₃, dif_neg hx₁, dif_neg hx₂]
              have hval : (x₁ - e) * (x₂ - e) * (x₃ - e) = (ℓ * (e - x₁) + y₁) ^ 2 := by
                have heval := congrArg (eval e) ((factoredCurve e a b).addPolynomial_slope h₁.1 h₂.1 hxy)
                have hlhs : ((factoredCurve e a b).addPolynomial x₁ y₁ ℓ).eval e = (ℓ * (e - x₁) + y₁) ^ 2 := by
                  simp [addPolynomial, polynomial, linePolynomial, factoredCurve]; ring
                have hrhs : (-((X - C x₁) * (X - C x₂) * (X - C x₃))).eval e = (x₁ - e) * (x₂ - e) * (x₃ - e) := by
                  simp; ring
                rw [hlhs, hrhs] at heval; exact heval.symm
              have hne_lhs : (x₁ - e) * (x₂ - e) * (x₃ - e) ≠ 0 :=
                mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂)) (sub_ne_zero.mpr hx₃)
              have hμ_ne : ℓ * (e - x₁) + y₁ ≠ 0 := fun h0 ↦ hne_lhs (by rw [hval, h0, zero_pow two_ne_zero])
              apply eq_of_mul_eq_one_sq; rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
              have hu : Units.mk0 (x₃ - e) (sub_ne_zero.mpr hx₃) *
                  (Units.mk0 (x₁ - e) (sub_ne_zero.mpr hx₁) * Units.mk0 (x₂ - e) (sub_ne_zero.mpr hx₂)) =
                  (Units.mk0 (ℓ * (e - x₁) + y₁) hμ_ne) ^ 2 := by
                ext; simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]; linear_combination hval
              rw [hu]; exact sq_mk_eq_one _

lemma exists_half_of_squares [DecidableEq F] [CharZero F] {e₁ e₂ e₃ : F}
    [(factoredCurve e₁ e₂ e₃).IsElliptic] (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h31 : e₃ ≠ e₁)
    {x y : F} (hP : (factoredCurve e₁ e₂ e₃).Nonsingular x y)
    (u₁ u₂ u₃ : F) (hu₁ : u₁ ^ 2 = x - e₁) (hu₂ : u₂ ^ 2 = x - e₂)
    (hu₃ : u₃ ^ 2 = x - e₃) (hy : u₁ * u₂ * u₃ = y) :
    ∃ Q : (factoredCurve e₁ e₂ e₃).Point, (2 : ℕ) • Q = Point.some x y hP := by
  have he₁ : e₁ = x - u₁ ^ 2 := by linear_combination hu₁
  have he₂ : e₂ = x - u₂ ^ 2 := by linear_combination hu₂
  have he₃ : e₃ = x - u₃ ^ 2 := by linear_combination hu₃
  have hsum12 : u₁ + u₂ ≠ 0 := fun h0 ↦ h12 (by rw [he₁, he₂]; linear_combination -(u₁ - u₂) * h0)
  have hsum23 : u₂ + u₃ ≠ 0 := fun h0 ↦ h23 (by rw [he₂, he₃]; linear_combination -(u₂ - u₃) * h0)
  have hsum31 : u₃ + u₁ ≠ 0 := fun h0 ↦ h31 (by rw [he₃, he₁]; linear_combination -(u₃ - u₁) * h0)
  let xQ : F := x + u₁ * u₂ + u₂ * u₃ + u₃ * u₁
  let yQ : F := (u₁ + u₂) * (u₂ + u₃) * (u₃ + u₁)
  have hyQ_ne : yQ ≠ 0 := mul_ne_zero (mul_ne_zero hsum12 hsum23) hsum31
  have hQ_ns : (factoredCurve e₁ e₂ e₃).Nonsingular xQ yQ :=
    equation_iff_nonsingular.mp ((factoredCurve_equation_iff _ _ _ _ _).mpr
      (by dsimp only [xQ, yQ]; rw [he₁, he₂, he₃]; ring))
  refine ⟨Point.some xQ yQ hQ_ns, ?_⟩
  rw [two_nsmul]
  have hyQ_neg : yQ ≠ (factoredCurve e₁ e₂ e₃).negY xQ yQ := by
    simp only [negY, factoredCurve, zero_mul, sub_zero]
    intro heq; exact hyQ_ne ((mul_eq_zero.mp (show (2 : F) * yQ = 0 by linear_combination heq)).resolve_left two_ne_zero)
  rw [Point.add_of_Y_ne hyQ_neg]; simp only [Point.some.injEq]
  have hslope : (factoredCurve e₁ e₂ e₃).slope xQ xQ yQ yQ = u₁ + u₂ + u₃ := by
    rw [slope_of_Y_ne rfl hyQ_neg]; simp only [negY, factoredCurve, zero_mul, sub_zero]
    rw [show yQ - -yQ = 2 * yQ by ring, div_eq_iff (mul_ne_zero two_ne_zero hyQ_ne)]
    dsimp only [xQ, yQ]; rw [he₁, he₂, he₃]; ring
  have hx_eq : (factoredCurve e₁ e₂ e₃).addX xQ xQ ((factoredCurve e₁ e₂ e₃).slope xQ xQ yQ yQ) = x := by
    rw [hslope]; simp only [addX, factoredCurve]; dsimp only [xQ]; rw [he₁, he₂, he₃]; ring
  refine ⟨hx_eq, ?_⟩
  rw [addY, negAddY, hx_eq, hslope]; simp only [negY, factoredCurve, zero_mul, sub_zero]
  dsimp only [xQ, yQ]; rw [← hy]; ring

lemma kernel_subset_two_mul [DecidableEq F] [CharZero F] {e₁ e₂ e₃ : F}
    [(factoredCurve e₁ e₂ e₃).IsElliptic] (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h31 : e₃ ≠ e₁)
    (P : (factoredCurve e₁ e₂ e₃).Point) (hφ₁ : descentFun h12 h31.symm P = 1)
    (hφ₂ : descentFun h12.symm h23 (eqPointAddEquiv (factoredCurve_swap12 e₁ e₂ e₃) P) = 1) :
    ∃ Q : (factoredCurve e₁ e₂ e₃).Point, (2 : ℕ) • Q = P := by
  cases P with
  | zero => exact ⟨0, nsmul_zero 2⟩
  | some x y hP =>
    have hEq := (factoredCurve_equation_iff e₁ e₂ e₃ x y).mp hP.1
    have hP2_ns : (factoredCurve e₂ e₁ e₃).Nonsingular x y := by rw [← factoredCurve_swap12]; exact hP
    have hP2_eq : eqPointAddEquiv (factoredCurve_swap12 e₁ e₂ e₃) (Point.some x y hP) =
        Point.some x y hP2_ns := by
      have hgen : ∀ {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂)
          (ha : W₁.toAffine.Nonsingular x y) (hb : W₂.toAffine.Nonsingular x y),
          eqPointAddEquiv h (Point.some x y ha) = Point.some x y hb := fun h _ _ ↦ by subst h; rfl
      exact hgen (factoredCurve_swap12 e₁ e₂ e₃) hP hP2_ns
    rw [hP2_eq] at hφ₂
    have hroots : ∃ u₁ u₂ u₃ : F,
        u₁ ^ 2 = x - e₁ ∧ u₂ ^ 2 = x - e₂ ∧ u₃ ^ 2 = x - e₃ ∧ u₁ * u₂ * u₃ = y := by
      by_cases hx₁ : x = e₁
      · subst x; have hy0 : y = 0 := sq_eq_zero_iff.mp (by simpa using hEq)
        simp only [descentFun, ↓reduceDIte, h12, mk_eq_one_iff_sq, Units.val_mk0] at hφ₁ hφ₂
        obtain ⟨s₁, hs₁⟩ := hφ₁; obtain ⟨u₂, hu₂⟩ := hφ₂
        refine ⟨0, u₂, s₁ / u₂, by ring, hu₂, ?_, by rw [hy0]; ring⟩
        rw [div_pow, hs₁, hu₂]; field_simp [sub_ne_zero.mpr h12]
      · by_cases hx₂ : x = e₂
        · subst x; have hy0 : y = 0 := sq_eq_zero_iff.mp (by simpa using hEq)
          simp only [descentFun, ↓reduceDIte, hx₁, mk_eq_one_iff_sq, Units.val_mk0] at hφ₁ hφ₂
          obtain ⟨u₁, hu₁⟩ := hφ₁; obtain ⟨s₂, hs₂⟩ := hφ₂
          refine ⟨u₁, 0, s₂ / u₁, hu₁, by ring, ?_, by rw [hy0]; ring⟩
          rw [div_pow, hs₂, hu₁]; field_simp [sub_ne_zero.mpr hx₁]
        · simp only [descentFun, ↓reduceDIte, hx₁, hx₂, mk_eq_one_iff_sq, Units.val_mk0] at hφ₁ hφ₂
          obtain ⟨u₁, hu₁⟩ := hφ₁; obtain ⟨u₂, hu₂⟩ := hφ₂
          have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hx₁ (sub_eq_zero.mp (by rw [← hu₁, h0, zero_pow two_ne_zero]))
          have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ hx₂ (sub_eq_zero.mp (by rw [← hu₂, h0, zero_pow two_ne_zero]))
          refine ⟨u₁, u₂, y / (u₁ * u₂), hu₁, hu₂, ?_, by field_simp [hu₁_ne, hu₂_ne]⟩
          rw [div_pow, mul_pow, hu₁, hu₂, hEq]; field_simp [sub_ne_zero.mpr hx₁, sub_ne_zero.mpr hx₂]
    obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, hy⟩ := hroots
    exact exists_half_of_squares h12 h23 h31 hP u₁ u₂ u₃ hu₁ hu₂ hu₃ hy

lemma valMod2_eq_one_of_sq {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (u w : Kˣ) (h : v.valuation K u = (v.valuation K w) ^ 2) :
    v.valuationOfNeZeroMod 2 (QuotientGroup.mk u) = 1 := by
  have hval : v.valuationOfNeZero u = v.valuationOfNeZero (w ^ 2) := by
    rw [← WithZero.coe_inj, v.valuationOfNeZero_eq, v.valuationOfNeZero_eq,
      Units.val_pow_eq_pow_val, map_pow]; exact h
  rw [← (show v.valuationOfNeZeroMod 2 (QuotientGroup.mk (w ^ 2)) = 1 by rw [sq_mk_eq_one w, map_one])]
  dsimp only [HeightOneSpectrum.valuationOfNeZeroMod, MonoidHom.comp_apply]
  apply congrArg (Int.quotientZMultiplesNatEquivZMod 2).toMultiplicative.toMonoidHom
  change QuotientGroup.map _ _ v.valuationOfNeZero _ (QuotientGroup.mk' _ u) =
    QuotientGroup.map _ _ v.valuationOfNeZero _ (QuotientGroup.mk' _ (w ^ 2))
  rw [QuotientGroup.map_mk', QuotientGroup.map_mk', hval]

lemma descentFun_mem_selmerGroup {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [DecidableEq K] [Algebra R K] [IsFractionRing R K] {e a b : R}
    (hea : algebraMap R K e ≠ algebraMap R K a) (heb : algebraMap R K e ≠ algebraMap R K b)
    (S : Set (HeightOneSpectrum R))
    (hS_ea : ∀ v ∉ S, v.valuation K (algebraMap R K (e - a)) = 1)
    (hS_eb : ∀ v ∉ S, v.valuation K (algebraMap R K (e - b)) = 1)
    (P : (factoredCurve (algebraMap R K e) (algebraMap R K a) (algebraMap R K b)).Point) :
    descentFun hea heb P ∈ selmerGroup (R := R) (K := K) (S := S) (n := 2) := by
  intro v hv
  cases P with
  | zero => exact map_one (v.valuationOfNeZeroMod 2)
  | some x y hP =>
    set φ := algebraMap R K
    have hvea : v.valuation K (φ e - φ a) = 1 := by rw [← map_sub]; exact hS_ea v hv
    have hveb : v.valuation K (φ e - φ b) = 1 := by rw [← map_sub]; exact hS_eb v hv
    by_cases hxe : x = φ e
    · subst hxe
      have hval : descentFun hea heb (Point.some (φ e) y hP) =
          QuotientGroup.mk (Units.mk0 ((φ e - φ a) * (φ e - φ b))
            (mul_ne_zero (sub_ne_zero.mpr hea) (sub_ne_zero.mpr heb))) := dif_pos rfl
      rw [hval]
      exact valMod2_eq_one_of_sq v _ 1 (by simp [hvea, hveb])
    · have hval : descentFun hea heb (Point.some x y hP) =
          QuotientGroup.mk (Units.mk0 (x - φ e) (sub_ne_zero.mpr hxe)) := dif_neg hxe
      rw [hval]
      have hEq := (factoredCurve_equation_iff _ _ _ x y).mp hP.1
      by_cases hgt : 1 < v.valuation K x
      · have hvxe := (v.valuation K).map_sub_eq_of_lt_left (lt_of_le_of_lt (v.valuation_le_one e) hgt)
        have hvxa := (v.valuation K).map_sub_eq_of_lt_left (lt_of_le_of_lt (v.valuation_le_one a) hgt)
        have hvxb := (v.valuation K).map_sub_eq_of_lt_left (lt_of_le_of_lt (v.valuation_le_one b) hgt)
        have hvy2 : (v.valuation K y) ^ 2 = (v.valuation K x) ^ 3 := by
          rw [← map_pow, hEq, map_mul, map_mul, hvxe, hvxa, hvxb, pow_succ, pow_two]
        have hx0 : x ≠ 0 := fun h0 ↦ not_lt_of_ge (zero_le_one' _) (by rwa [h0, map_zero] at hgt)
        have hy0 : y ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero, zero_pow two_ne_zero] at hvy2
          exact ne_of_lt (pow_pos (lt_trans (zero_lt_one' _) hgt) 3) hvy2
        refine valMod2_eq_one_of_sq v _ (Units.mk0 (y / x) (div_ne_zero hy0 hx0)) ?_
        simp only [Units.val_mk0, map_div₀, div_pow, φ, hvxe, hvy2]
        rw [eq_div_iff (pow_ne_zero 2 ((v.valuation K).ne_zero_iff.mpr hx0)), ← pow_succ']
      · have hvxe_le := (v.valuation K).map_sub_le (le_of_not_gt hgt) (v.valuation_le_one e)
        by_cases hvxe1 : v.valuation K (x - φ e) = 1
        · exact valMod2_eq_one_of_sq v _ 1 (by simp [hvxe1])
        · have hvxe_lt := lt_of_le_of_ne hvxe_le hvxe1
          have hvxa1 : v.valuation K (x - φ a) = 1 := by
            rw [show x - φ a = (x - φ e) + (φ e - φ a) by ring,
              (v.valuation K).map_add_eq_of_lt_right (by rwa [hvea]), hvea]
          have hvxb1 : v.valuation K (x - φ b) = 1 := by
            rw [show x - φ b = (x - φ e) + (φ e - φ b) by ring,
              (v.valuation K).map_add_eq_of_lt_right (by rwa [hveb]), hveb]
          have hvy2 : (v.valuation K y) ^ 2 = v.valuation K (x - φ e) := by
            rw [← map_pow, hEq, map_mul, map_mul, hvxa1, hvxb1, mul_one, mul_one]
          have hy0 : y ≠ 0 := fun h0 ↦ by
            rw [h0, map_zero, zero_pow two_ne_zero] at hvy2
            exact ((v.valuation K).ne_zero_iff.mpr (sub_ne_zero.mpr hxe)) hvy2.symm
          exact valMod2_eq_one_of_sq v _ (Units.mk0 y hy0) (by simp [hvy2])

lemma exists_factored_variableChange {L : Type*} [Field L] [NumberField L]
    (E : Affine L) [E.IsElliptic] (hs : E.twoTorsionPolynomial.toPoly.Splits) :
    ∃ (e₁ e₂ e₃ : 𝓞 L) (C : VariableChange L),
      C • (E : WeierstrassCurve L) =
        factoredCurve (algebraMap (𝓞 L) L e₁) (algebraMap (𝓞 L) L e₂) (algebraMap (𝓞 L) L e₃) := by
  set φ := algebraMap (𝓞 L) L
  have hφ := IsFractionRing.injective (𝓞 L) L
  let p : L[X] := E.twoTorsionPolynomial.toPoly
  have hp_def : p = C 4 * X ^ 3 + C E.b₂ * X ^ 2 + C (2 * E.b₄) * X + C E.b₆ := by
    simp [p, twoTorsionPolynomial, Cubic.toPoly]
  have hdeg : p.natDegree = 3 := by rw [hp_def]; compute_degree!
  have hlc : p.leadingCoeff = 4 := by rw [Polynomial.leadingCoeff, hdeg, hp_def]; simp
  have hcard : p.roots.card = 3 := by rw [← hs.natDegree_eq_card_roots, hdeg]
  obtain ⟨r₁, r₂, r₃, hroots⟩ : ∃ r₁ r₂ r₃ : L, p.roots = {r₁, r₂, r₃} := by
    induction h : p.roots using Quotient.inductionOn with
    | h l =>
      rw [h] at hcard
      match l with
      | [r₁, r₂, r₃] => exact ⟨r₁, r₂, r₃, rfl⟩
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hcard
  have hprod : C 4 * X ^ 3 + C E.b₂ * X ^ 2 + C (2 * E.b₄) * X + C E.b₆ =
      C 4 * X ^ 3 + C (-4 * (r₁ + r₂ + r₃)) * X ^ 2 +
        C (4 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁)) * X + C (-4 * (r₁ * r₂ * r₃)) := by
    have h := hs.eq_prod_roots; rw [hlc, hroots] at h
    calc _ = p := hp_def.symm
      _ = C 4 * ((X - C r₁) * (X - C r₂) * (X - C r₃)) := by
            simpa [Multiset.map_cons, Multiset.prod_cons, mul_assoc] using h
      _ = _ := by simp only [map_neg, map_mul, map_add, map_ofNat]; ring
  have hb₂ : E.b₂ = -4 * (r₁ + r₂ + r₃) := by
    have h := congrArg (fun q : L[X] ↦ q.coeff 2) hprod
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h; linear_combination h
  have hb₄ : E.b₄ = 2 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by
    have h := congrArg (fun q : L[X] ↦ q.coeff 1) hprod
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h; norm_num at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : L) * (E.b₄ - 2 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁)) = 0 by
      linear_combination h)).resolve_left two_ne_zero)
  have hb₆ : E.b₆ = -4 * (r₁ * r₂ * r₃) := by
    have h := congrArg (fun q : L[X] ↦ q.coeff 0) hprod
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    norm_num at h; linear_combination h
  obtain ⟨⟨a₁, d₁⟩, hd₁⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) r₁
  obtain ⟨⟨a₂, d₂⟩, hd₂⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) r₂
  obtain ⟨⟨a₃, d₃⟩, hd₃⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 L)) r₃
  let d : 𝓞 L := (d₁ : 𝓞 L) * (d₂ : 𝓞 L) * (d₃ : 𝓞 L)
  have hd_ne : φ d ≠ 0 := by
    simp only [d, map_mul]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero_iff _ hφ).mpr (nonZeroDivisors.coe_ne_zero d₁))
      ((map_ne_zero_iff _ hφ).mpr (nonZeroDivisors.coe_ne_zero d₂)))
      ((map_ne_zero_iff _ hφ).mpr (nonZeroDivisors.coe_ne_zero d₃))
  let e₁ : 𝓞 L := d * (a₁ * (d₂ : 𝓞 L) * (d₃ : 𝓞 L))
  let e₂ : 𝓞 L := d * (a₂ * (d₁ : 𝓞 L) * (d₃ : 𝓞 L))
  let e₃ : 𝓞 L := d * (a₃ * (d₁ : 𝓞 L) * (d₂ : 𝓞 L))
  have he₁ : φ e₁ = φ d ^ 2 * r₁ := by
    dsimp only at hd₁; simp only [e₁, d, map_mul]; linear_combination -φ d₁ * φ d₂ ^ 2 * φ d₃ ^ 2 * hd₁
  have he₂ : φ e₂ = φ d ^ 2 * r₂ := by
    dsimp only at hd₂; simp only [e₂, d, map_mul]; linear_combination -φ d₁ ^ 2 * φ d₂ * φ d₃ ^ 2 * hd₂
  have he₃ : φ e₃ = φ d ^ 2 * r₃ := by
    dsimp only at hd₃; simp only [e₃, d, map_mul]; linear_combination -φ d₁ ^ 2 * φ d₂ ^ 2 * φ d₃ * hd₃
  let C₁ : VariableChange L := ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩
  let C₂ : VariableChange L := ⟨(Units.mk0 (φ d) hd_ne)⁻¹, 0, 0, 0⟩
  refine ⟨e₁, e₂, e₃, C₂ * C₁, ?_⟩
  rw [mul_smul]
  have hW₁ : C₁ • (E : WeierstrassCurve L) = factoredCurve r₁ r₂ r₃ := by
    rw [WeierstrassCurve.b₂] at hb₂; rw [WeierstrassCurve.b₄] at hb₄; rw [WeierstrassCurve.b₆] at hb₆
    ext
    · simp only [variableChange_def, C₁, factoredCurve, inv_one, Units.val_one]; field_simp; ring
    · simp only [variableChange_def, C₁, factoredCurve, inv_one, Units.val_one]; field_simp; linear_combination hb₂
    · simp only [variableChange_def, C₁, factoredCurve, inv_one, Units.val_one]; field_simp; ring
    · simp only [variableChange_def, C₁, factoredCurve, inv_one, Units.val_one]; field_simp; linear_combination hb₄
    · simp only [variableChange_def, C₁, factoredCurve, inv_one, Units.val_one]; field_simp; linear_combination hb₆
  rw [hW₁]
  ext
  · simp [variableChange_def, C₂, factoredCurve]
  · simp only [variableChange_def, C₂, factoredCurve, inv_inv, Units.val_mk0, he₁, he₂, he₃]; ring
  · simp [variableChange_def, C₂, factoredCurve]
  · simp only [variableChange_def, C₂, factoredCurve, inv_inv, Units.val_mk0, he₁, he₂, he₃]; ring
  · simp only [variableChange_def, C₂, factoredCurve, inv_inv, Units.val_mk0, he₁, he₂, he₃]; ring

theorem finite_quot_two_of_splits {L : Type*} [Field L] [NumberField L] [DecidableEq L]
    (E : Affine L) [E.IsElliptic] (hs : E.twoTorsionPolynomial.toPoly.Splits) :
    Finite (E.Point ⧸ DoubleSubgroup E.Point) := by
  set φ := algebraMap (𝓞 L) L
  obtain ⟨e₁, e₂, e₃, C, hCE⟩ := exists_factored_variableChange E hs
  let E' : Affine L := factoredCurve (φ e₁) (φ e₂) (φ e₃)
  have hE'_ell : E'.IsElliptic := by
    have : (C • (E : WeierstrassCurve L)).IsElliptic := inferInstance
    rwa [hCE] at this
  have hΔ_eq : E'.Δ = 16 * (φ e₁ - φ e₂) ^ 2 * (φ e₂ - φ e₃) ^ 2 * (φ e₃ - φ e₁) ^ 2 := by
    simp only [Δ, b₂, b₄, b₆, b₈, E', factoredCurve]; ring
  have hΔ_ne : 16 * (φ e₁ - φ e₂) ^ 2 * (φ e₂ - φ e₃) ^ 2 * (φ e₃ - φ e₁) ^ 2 ≠ 0 :=
    hΔ_eq ▸ hE'_ell.isUnit.ne_zero
  have h12 : φ e₁ ≠ φ e₂ := fun h ↦ hΔ_ne (by simp [h])
  have h23 : φ e₂ ≠ φ e₃ := fun h ↦ hΔ_ne (by simp [h])
  have h31 : φ e₃ ≠ φ e₁ := fun h ↦ hΔ_ne (by simp [h])
  let D : 𝓞 L := (e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)
  have hD_ne : φ D ≠ 0 := by
    simp only [D, map_mul, map_sub]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23)) (sub_ne_zero.mpr h31)
  let S : Set (HeightOneSpectrum (𝓞 L)) := HeightOneSpectrum.Support (𝓞 L) (φ D)⁻¹
  have hS_fin : S.Finite := HeightOneSpectrum.Support.finite (𝓞 L) (φ D)⁻¹
  have hD_unit : ∀ v ∉ S, v.valuation L (φ D) = 1 := fun v hv ↦ by
    have hnotgt : ¬ (1 < v.valuation L (φ D)⁻¹) := hv
    have hle_inv : (v.valuation L (φ D))⁻¹ ≤ 1 := by simpa only [map_inv₀] using le_of_not_gt hnotgt
    have hge1 : 1 ≤ v.valuation L (φ D) := calc
      (1 : WithZero (Multiplicative ℤ)) = v.valuation L (φ D) * (v.valuation L (φ D))⁻¹ :=
        (mul_inv_cancel₀ ((v.valuation L).ne_zero_iff.mpr hD_ne)).symm
      _ ≤ v.valuation L (φ D) * 1 := by gcongr
      _ = v.valuation L (φ D) := mul_one _
    exact le_antisymm (v.valuation_le_one D) hge1
  have hfac : ∀ {x y : 𝓞 L}, x * y = D → ∀ v ∉ S, v.valuation L (φ x) = 1 := fun {x y} hxy v hv ↦ by
    have h1 : v.valuation L (φ x) * v.valuation L (φ y) = 1 := by
      rw [← map_mul, ← map_mul, hxy]; exact hD_unit v hv
    by_contra hne
    exact ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (v.valuation_le_one y))
      (lt_of_le_of_ne (v.valuation_le_one x) hne)) h1
  have hv12 := hfac (x := e₁ - e₂) (y := (e₂ - e₃) * (e₃ - e₁)) (by dsimp only [D]; ring)
  have hv23 := hfac (x := e₂ - e₃) (y := (e₁ - e₂) * (e₃ - e₁)) (by dsimp only [D]; ring)
  have hv31 := hfac (x := e₃ - e₁) (y := (e₁ - e₂) * (e₂ - e₃)) (by dsimp only [D]; ring)
  have hv13 : ∀ v ∉ S, v.valuation L (φ (e₁ - e₃)) = 1 := fun v hv ↦ by
    rw [show e₁ - e₃ = -(e₃ - e₁) by ring, map_neg, Valuation.map_neg]; exact hv31 v hv
  have hv21 : ∀ v ∉ S, v.valuation L (φ (e₂ - e₁)) = 1 := fun v hv ↦ by
    rw [show e₂ - e₁ = -(e₁ - e₂) by ring, map_neg, Valuation.map_neg]; exact hv12 v hv
  let swap12 := eqPointAddEquiv (factoredCurve_swap12 (φ e₁) (φ e₂) (φ e₃))
  let Sel := selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2)
  have : Finite Sel := finite_selmerGroup L S hS_fin
  let ψ₁ : E'.Point → Sel := fun P ↦ ⟨descentFun h12 h31.symm P, descentFun_mem_selmerGroup h12 h31.symm S hv12 hv13 P⟩
  let ψ₂ : E'.Point → Sel := fun P ↦ ⟨descentFun h12.symm h23 (swap12 P), descentFun_mem_selmerGroup h12.symm h23 S hv21 hv23 (swap12 P)⟩
  let f' : E'.Point →+ Additive (Sel × Sel) := {
    toFun := fun P ↦ Additive.ofMul (ψ₁ P, ψ₂ P)
    map_zero' := by
      change Additive.ofMul (ψ₁ 0, ψ₂ 0) = Additive.ofMul (1, 1); congr 1; apply Prod.ext <;> apply Subtype.ext
      · rfl
      · change descentFun h12.symm h23 (swap12 0) = 1; rw [map_zero]; rfl
    map_add' := fun P Q ↦ by
      change Additive.ofMul (ψ₁ (P + Q), ψ₂ (P + Q)) = Additive.ofMul (ψ₁ P * ψ₁ Q, ψ₂ P * ψ₂ Q)
      congr 1; apply Prod.ext <;> apply Subtype.ext
      · exact descentFun_add h12 h31.symm P Q
      · change descentFun h12.symm h23 (swap12 (P + Q)) =
          descentFun h12.symm h23 (swap12 P) * descentFun h12.symm h23 (swap12 Q)
        rw [map_add, descentFun_add]
  }
  let iso : E'.Point ≃+ E.Point := (eqPointAddEquiv hCE.symm).trans (variableChangeAddEquiv E C)
  let f : E.Point →+ Additive (Sel × Sel) := f'.comp iso.symm.toAddMonoidHom
  have hker : f.ker ≤ DoubleSubgroup E.Point := fun P hP ↦ by
    have hpair : (ψ₁ (iso.symm P), ψ₂ (iso.symm P)) = (1, 1) := Additive.ofMul.injective hP
    obtain ⟨Q', hQ'⟩ := kernel_subset_two_mul h12 h23 h31 (iso.symm P)
      (congrArg Subtype.val (congrArg Prod.fst hpair)) (congrArg Subtype.val (congrArg Prod.snd hpair))
    exact ⟨iso Q', by change (2 : ℕ) • iso Q' = P; rw [← map_nsmul, hQ', iso.apply_symm_apply]⟩
  have hdouble_le : DoubleSubgroup E.Point ≤ f.ker := by
    rintro _ ⟨Q, rfl⟩; change f ((2 : ℕ) • Q) = 0; rw [map_nsmul, two_nsmul]
    apply Additive.toMul.injective
    change (ψ₁ (iso.symm Q) * ψ₁ (iso.symm Q), ψ₂ (iso.symm Q) * ψ₂ (iso.symm Q)) = (1, 1)
    apply Prod.ext <;> apply Subtype.ext <;> exact mul_self_eq_one_sq _
  refine Finite.of_injective (QuotientAddGroup.lift (DoubleSubgroup E.Point) f hdouble_le) fun q₁ q₂ hq ↦ ?_
  induction q₁ using QuotientAddGroup.induction_on with
  | H P₁ =>
    induction q₂ using QuotientAddGroup.induction_on with
    | H P₂ =>
      rw [QuotientAddGroup.eq]
      exact hker (by rw [AddMonoidHom.mem_ker, map_add, map_neg, neg_add_eq_zero]; exact hq)

end TwoDescent

section GaloisDescentAndMain

lemma finite_two_torsion {L : Type*} [Field L] [CharZero L] [DecidableEq L] (W : Affine L) :
    Finite {T : W.Point | (2 : ℕ) • T = 0} := by
  let p : L[X] := W.twoTorsionPolynomial.toPoly
  have hp_def : p = C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ := by
    simp [p, twoTorsionPolynomial, Cubic.toPoly]
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have h3 := congrArg (fun q : L[X] ↦ q.coeff 3) (hp_def.symm.trans h0); simp at h3
  exact (finite_points_of_xRep_image W <|
    ((Set.finite_singleton (![1, 0] : Fin 2 → L)).union
      (p.roots.toFinset.finite_toSet.image (fun x ↦ ![x, 1]))).subset <| by
      rintro _ ⟨T, hT, rfl⟩
      cases T with
      | zero => exact Or.inl rfl
      | some x y h =>
        refine Or.inr ⟨x, ?_, Point.xRep_some h⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def]
        have h2T : Point.some x y h = -Point.some x y h :=
          eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using hT)
        rw [Point.neg_some, Point.some.injEq] at h2T
        have hψ0 : 2 * y + W.a₁ * x + W.a₃ = 0 := by
          have hy := h2T.2; simp only [negY] at hy; linear_combination hy
        have hEq := (W.equation_iff x y).mp h.1
        rw [hp_def]; simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, b₂, b₄, b₆]
        linear_combination (2 * y + W.a₁ * x + W.a₃) * hψ0 - 4 * hEq).to_subtype

theorem finite_quot_two {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] : Finite (E.Point ⧸ DoubleSubgroup E.Point) := by
  classical
  let L := E.twoTorsionPolynomial.toPoly.SplittingField
  have : FiniteDimensional K L := inferInstance
  have : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  have : NumberField L := {}
  have : IsGalois K L := {}
  have : (E.baseChange L).IsElliptic := (inferInstance : (E.map (algebraMap K L)).IsElliptic)
  have hEL_splits : (E.baseChange L).twoTorsionPolynomial.toPoly.Splits := by
    have heq : (E.baseChange L).twoTorsionPolynomial.toPoly =
        E.twoTorsionPolynomial.toPoly.map (algebraMap K L) := by
      change (E.map (algebraMap K L)).twoTorsionPolynomial.toPoly = _
      simp [twoTorsionPolynomial, Cubic.toPoly, map_b₂, map_b₄, map_b₆, map_ofNat]
    rw [heq]; exact SplittingField.splits E.twoTorsionPolynomial.toPoly
  have : Finite ((E.baseChange L).Point ⧸ DoubleSubgroup (E.baseChange L).Point) :=
    finite_quot_two_of_splits (E.baseChange L) hEL_splits
  let ι : (E.baseChange K).Point →+ (E.baseChange L).Point := Point.baseChange K L
  let ιbar := QuotientAddGroup.map (DoubleSubgroup (E.baseChange K).Point)
    (DoubleSubgroup (E.baseChange L).Point) ι (by rintro _ ⟨P, rfl⟩; exact ⟨ι P, by simp [map_nsmul]⟩)
  have : Finite {T : (E.baseChange L).Point | (2 : ℕ) • T = 0} := finite_two_torsion (E.baseChange L)
  have hker_fin : Finite ιbar.ker := by
    have hmem : ∀ q : ιbar.ker, ι q.1.out ∈ DoubleSubgroup (E.baseChange L).Point := fun q ↦ by
      have hq : ιbar q.1 = 0 := q.2; rw [← Quotient.out_eq q.1] at hq
      have h0 : QuotientAddGroup.mk (s := DoubleSubgroup (E.baseChange L).Point) (ι q.1.out) =
          QuotientAddGroup.mk 0 := hq
      rwa [QuotientAddGroup.eq, add_zero, neg_mem_iff] at h0
    let QOf : ιbar.ker → (E.baseChange L).Point := fun q ↦ (hmem q).choose
    have hQOf : ∀ q : ιbar.ker, (2 : ℕ) • QOf q = ι q.1.out := fun q ↦ (hmem q).choose_spec
    let cocycle : ιbar.ker → ((L ≃ₐ[K] L) → {T : (E.baseChange L).Point | (2 : ℕ) • T = 0}) :=
      fun q σ ↦ ⟨Point.map σ.toAlgHom (QOf q) - QOf q, by
        have h1 : (2 : ℕ) • Point.map σ.toAlgHom (QOf q) = (2 : ℕ) • QOf q := by
          rw [← map_nsmul, hQOf q, Point.map_baseChange]
        change (2 : ℕ) • (Point.map σ.toAlgHom (QOf q) - QOf q) = 0
        simp only [two_nsmul] at h1 ⊢
        rw [show Point.map σ.toAlgHom (QOf q) - QOf q + (Point.map σ.toAlgHom (QOf q) - QOf q) =
          (Point.map σ.toAlgHom (QOf q) + Point.map σ.toAlgHom (QOf q)) - (QOf q + QOf q) by abel, h1, sub_self]⟩
    refine Finite.of_injective cocycle fun q₁ q₂ hcoc ↦ ?_
    have hfix : ∀ σ : L ≃ₐ[K] L, Point.map σ.toAlgHom (QOf q₁ - QOf q₂) = QOf q₁ - QOf q₂ := fun σ ↦ by
      have hσ := congrArg Subtype.val (congrFun hcoc σ); dsimp only [cocycle] at hσ
      rw [map_sub, ← sub_eq_zero]; rw [← sub_eq_zero] at hσ; rw [← hσ]; abel
    have hdesc : ∃ R : (E.baseChange K).Point, ι R = QOf q₁ - QOf q₂ := by
      cases hD : QOf q₁ - QOf q₂ with
      | zero => exact ⟨0, map_zero ι⟩
      | some x y hxy =>
        have hx_mem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := fun ⟨σ, _⟩ ↦ by
          have hσ := hfix σ; rw [hD, Point.map_some, Point.some.injEq] at hσ; exact hσ.1
        have hy_mem : y ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := fun ⟨σ, _⟩ ↦ by
          have hσ := hfix σ; rw [hD, Point.map_some, Point.some.injEq] at hσ; exact hσ.2
        rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hx_mem hy_mem
        obtain ⟨x₀, hx₀⟩ := hx_mem; obtain ⟨y₀, hy₀⟩ := hy_mem
        have hns₀ : (E.baseChange K).Nonsingular x₀ y₀ := by
          rw [← E.baseChange_nonsingular (f := Algebra.ofId K L) (Algebra.ofId K L).injective]
          simpa only [Algebra.ofId_apply, hx₀, hy₀] using hxy
        exact ⟨Point.some x₀ y₀ hns₀, by
          change Point.some (algebraMap K L x₀) (algebraMap K L y₀) _ = Point.some x y hxy
          simp only [hx₀, hy₀]⟩
    obtain ⟨R, hR⟩ := hdesc
    have hιeq : ι (q₁.1.out - q₂.1.out) = ι ((2 : ℕ) • R) := by
      rw [map_sub, map_nsmul, hR, ← hQOf q₁, ← hQOf q₂]; simp only [two_nsmul]; abel
    apply Subtype.ext
    rw [← Quotient.out_eq q₁.1, ← Quotient.out_eq q₂.1, QuotientAddGroup.eq,
      show -q₁.1.out + q₂.1.out = -(q₁.1.out - q₂.1.out) by abel]
    exact neg_mem ⟨R, (Point.map_injective (Algebra.ofId K L) hιeq).symm⟩
  exact WeierstrassCurve.map_id E ▸ @finite_of_addMonoidHom _ _ _ _ ιbar _ hker_fin

theorem mordell_weil_nf
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    Module.Finite ℤ E.Point :=
  module_finite_of_finite_quot_two E (finite_quot_two E)

end GaloisDescentAndMain

section DyadicGrowth

abbrev Pow2Subgroup (n : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G :=
  (nsmulAddMonoidHom (2 ^ n) : G →+ G).range

lemma finite_torsion_of_module_finite (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    Finite (Submodule.torsion ℤ A) := by
  classical
  have : Module.Finite ℤ (Submodule.torsion ℤ A) := inferInstance
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := Submodule.torsion ℤ A)
  have hord : ∀ x : s, ∃ m : ℕ, 0 < m ∧ m • x.1 = 0 := fun x ↦ by
    obtain ⟨⟨c, hc0⟩, hcx⟩ := x.1.2
    have hcx' : c • (x.1 : A) = 0 := hcx
    have hc : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc0
    refine ⟨c.natAbs, Int.natAbs_pos.mpr hc, Subtype.ext ?_⟩
    rw [AddSubgroupClass.coe_nsmul, ZeroMemClass.coe_zero, ← natCast_zsmul]
    rcases Int.natAbs_eq c with h | h
    · rw [← h]; exact hcx'
    · have : (c.natAbs : ℤ) = -c := by omega
      rw [this, neg_smul, hcx', neg_zero]
  let mOf : s → ℕ := fun x ↦ (hord x).choose
  have hm_pos : ∀ x : s, 0 < mOf x := fun x ↦ (hord x).choose_spec.1
  have hm_zero : ∀ x : s, mOf x • x.1 = 0 := fun x ↦ (hord x).choose_spec.2
  let f : (∀ x : s, Fin (mOf x)) → Submodule.torsion ℤ A := fun a ↦ ∑ x : s, (a x : ℕ) • x.1
  refine Finite.of_surjective f fun y ↦ ?_
  have hy : y ∈ Submodule.span ℤ (s : Set (Submodule.torsion ℤ A)) := by rw [hs]; trivial
  obtain ⟨g, hg⟩ := (Finsupp.mem_span_iff_linearCombination ℤ _ y).mp hy
  let a : ∀ x : s, Fin (mOf x) := fun x ↦
    ⟨(g x % (mOf x : ℤ)).toNat, by
      have hm0 : (0 : ℤ) < (mOf x : ℤ) := Int.natCast_pos.mpr (hm_pos x)
      have h1 := Int.emod_nonneg (g x) hm0.ne'
      have h2 := Int.emod_lt_of_pos (g x) hm0
      omega⟩
  refine ⟨a, ?_⟩
  dsimp only [f]
  rw [← hg, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype g (fun i c ↦ c • i.1) (fun _ ↦ zero_smul ℤ _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hm0 : (0 : ℤ) < (mOf x : ℤ) := Int.natCast_pos.mpr (hm_pos x)
  have hdiv : g x = (mOf x : ℤ) * (g x / (mOf x : ℤ)) + ((a x : ℕ) : ℤ) := by
    have hmod : ((a x : ℕ) : ℤ) = g x % (mOf x : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (g x) hm0.ne')
    rw [hmod, add_comm, Int.emod_add_mul_ediv]
  conv_rhs => rw [hdiv, add_smul, mul_smul, smul_comm (mOf x : ℤ)]
  rw [show (mOf x : ℤ) • x.1 = 0 by simpa using hm_zero x, smul_zero, zero_add, natCast_zsmul]

lemma dyadic_growth_of_module_finite (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    let D (n : ℕ) := Nat.card (A ⧸ Pow2Subgroup n A)
    ∀ᶠ n in Filter.atTop, 0 < D n ∧ D (n + 1) = 2 ^ (Module.finrank ℤ A) * D n := by
  classical
  let T := Submodule.torsion ℤ A
  have hTfin : Finite T := finite_torsion_of_module_finite A
  obtain ⟨r, ⟨g⟩⟩ := @Module.basisOfFiniteTypeTorsionFree' ℤ _ (A ⧸ T) _ _ _ _ _ _
  have hr : Module.finrank ℤ A = r := by
    rw [← finrank_quotient_eq_of_le_torsion (le_refl T), g.finrank_eq,
      Module.finrank_finsupp_self, Fintype.card_fin]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property _ LinearMap.id T.mkQ_surjective
  let e : A ≃+ T × (Fin r → ℤ) :=
    ((lequivProdOfRightSplitExact T.injective_subtype
      (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hs).symm.trans
      ((LinearEquiv.refl ℤ T).prodCongr (g.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r))))).toAddEquiv
  have hcard : ∀ n : ℕ, Nat.card (A ⧸ Pow2Subgroup n A) = Nat.card (T ⧸ Pow2Subgroup n T) * (2 ^ n) ^ r := fun n ↦ by
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
    let Φ : A →+ (T ⧸ Pow2Subgroup n T) × (Fin r → ZMod (2 ^ n)) := {
      toFun := fun a ↦ (QuotientAddGroup.mk (e a).1, fun i ↦ ((e a).2 i : ZMod (2 ^ n)))
      map_zero' := by ext <;> simp
      map_add' := fun a b ↦ by ext <;> simp
    }
    have hsurj : Function.Surjective Φ := fun ⟨qt, z⟩ ↦ by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective qt
      refine ⟨e.symm (t, fun i ↦ (ZMod.val (z i) : ℤ)), ?_⟩
      ext
      · simp [Φ]
      · simp [Φ]
    have hker : Φ.ker = Pow2Subgroup n A := by
      ext a
      simp only [AddMonoidHom.mem_ker, Prod.ext_iff, Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Prod.fst_zero, Prod.snd_zero, QuotientAddGroup.eq_zero_iff, funext_iff, Pi.zero_apply,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨⟨t, ht⟩, hz⟩
        choose w hw using hz
        refine ⟨e.symm (t, w), e.injective ?_⟩
        apply Prod.ext
        · simpa [map_nsmul] using ht
        · ext i; simp [map_nsmul, hw i]
      · rintro ⟨b, rfl⟩
        exact ⟨⟨(e b).1, by simp [map_nsmul]⟩, fun i ↦ ⟨(e b).2 i, by simp [map_nsmul]⟩⟩
    have heqv := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj)
    rw [Nat.card_congr heqv.toEquiv, Nat.card_prod, Nat.card_pi]
    simp [Nat.card_eq_fintype_card]
  let N : ℕ := Nat.card T
  have hNpos : 0 < N := Nat.card_pos
  let k : ℕ := N.factorization 2
  let m : ℕ := N / 2 ^ k
  have hNm : 2 ^ k * m = N := Nat.ordProj_mul_ordCompl_eq_self N 2
  have hcop : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two hNpos.ne'
  have hstab : ∀ n : ℕ, k ≤ n → Pow2Subgroup (n + 1) T = Pow2Subgroup n T := fun n hn ↦ by
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩; exact ⟨2 • t, by simp [pow_succ, mul_smul]⟩
    · rintro _ ⟨t, rfl⟩
      have hbez : (Nat.gcd 2 m : ℤ) = 2 * Nat.gcdA 2 m + m * Nat.gcdB 2 m := Nat.gcd_eq_gcd_ab 2 m
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      refine ⟨Nat.gcdA 2 m • t, ?_⟩
      change (2 ^ (n + 1) : ℕ) • (Nat.gcdA 2 m • t) = (2 ^ n : ℕ) • t
      have hNt : N • t = 0 := by
        let _ : Fintype T := Fintype.ofFinite T
        obtain ⟨q, hq⟩ := addOrderOf_dvd_card (x := t)
        have hNcard : N = Fintype.card T := Nat.card_eq_fintype_card
        rw [hNcard, hq, mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]
      have hmt : (2 ^ n * m) • t = 0 := by
        rw [show 2 ^ n * m = 2 ^ (n - k) * (2 ^ k * m) by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hn],
          hNm, mul_smul, hNt, smul_zero]
      have h1 : ((2 * Nat.gcdA 2 m + m * Nat.gcdB 2 m : ℤ) • ((2 ^ n : ℕ) • t)) = (2 ^ n : ℕ) • t := by
        rw [← hbez, one_zsmul]
      rw [← h1, add_smul, mul_smul, mul_smul]
      have hterm2 : (m : ℤ) • (Nat.gcdB 2 m • ((2 ^ n : ℕ) • t)) = 0 := by
        rw [smul_comm (m : ℤ), natCast_zsmul, ← mul_smul, mul_comm, hmt, smul_zero]
      rw [hterm2, add_zero, smul_comm (2 : ℤ), pow_succ', mul_smul,
        smul_comm (Nat.gcdA 2 m), smul_comm (Nat.gcdA 2 m), ← natCast_zsmul]
      rfl
  have hHk : ∀ n : ℕ, k ≤ n → Pow2Subgroup n T = Pow2Subgroup k T := fun n hn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => simp
    | succ d ih => rw [← add_assoc, hstab (k + d) (Nat.le_add_right k d), ih (Nat.le_add_right k d)]
  refine Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
  have hDT : 0 < Nat.card (T ⧸ Pow2Subgroup k T) := Nat.card_pos
  have hDn : Nat.card (A ⧸ Pow2Subgroup n A) = Nat.card (T ⧸ Pow2Subgroup k T) * (2 ^ n) ^ r := by
    rw [hcard n, hHk n hn]
  have hDn1 : Nat.card (A ⧸ Pow2Subgroup (n + 1) A) = Nat.card (T ⧸ Pow2Subgroup k T) * (2 ^ (n + 1)) ^ r := by
    rw [hcard (n + 1), hHk (n + 1) (Nat.le_succ_of_le hn)]
  refine ⟨?_, ?_⟩
  · change 0 < Nat.card (A ⧸ Pow2Subgroup n A); rw [hDn]; positivity
  · change Nat.card (A ⧸ Pow2Subgroup (n + 1) A) = 2 ^ Module.finrank ℤ A * Nat.card (A ⧸ Pow2Subgroup n A)
    rw [hDn1, hDn, hr, pow_succ', mul_pow]; ring

theorem dyadic_growth
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    ∀ᶠ n in Filter.atTop, 0 < D n ∧ D (n + 1) = 2 ^ (Module.finrank ℤ E.Point) * D n := by
  have : Module.Finite ℤ E.Point := mordell_weil_nf K E
  exact dyadic_growth_of_module_finite E.Point

end DyadicGrowth

end OMA_MWNF

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2.H1 :=
  fun K _ _ _ E _ => OMA_MWNF.dyadic_growth K E
