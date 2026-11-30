import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1
import Mathlib

/-! Complete 2-descent map into the 2-Selmer group. -/

namespace OMA_S14

open WeierstrassCurve Polynomial NumberField IsDedekindDomain QuotientGroup
open WeierstrassCurve.Affine (Point equation_iff negY addX addY negAddY nonsingular_add nonsingular_neg slope_of_X_ne slope_of_Y_ne)
open WeierstrassCurve.Affine.Point (add_of_Y_eq add_some add_of_Y_ne)
open Units (val_mul val_inv_eq_inv_val val_pow_eq_pow_val val_mk0)

abbrev sqSub (G : Type*) [CommGroup G] : Subgroup G := (powMonoidHom 2 : G →* G).range
abbrev SqQ (F : Type*) [Field F] := Fˣ ⧸ sqSub Fˣ

lemma nz {α : Type*} [AddGroup α] {a b : α} (h : a ≠ b) : a - b ≠ 0 := sub_ne_zero.mpr h

section Descent

variable {F : Type*} [Field F]

lemma vc_eq_iff (C : VariableChange F) (W : Affine F) (x y : F) :
    W.Equation (x * (C.u : F) ^ 2 + C.r) (y * (C.u : F) ^ 3 + x * C.s * (C.u : F) ^ 2 + C.t) ↔
      (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff, variableChange_def, val_inv_eq_inv_val]
  constructor <;> intro h <;> (field_simp [hu] at h ⊢; linear_combination h)

noncomputable def vcAddEquiv [DecidableEq F] (C : VariableChange F) (W : Affine F) [W.IsElliptic] :
    (C • W).toAffine.Point ≃+ W.Point := by
  let W' := (C • W).toAffine; let u : F := C.u
  let fx := fun x => x * u ^ 2 + C.r; let fy := fun x y => y * u ^ 3 + x * C.s * u ^ 2 + C.t
  let gx := fun x => (x - C.r) * u⁻¹ ^ 2; let gy := fun x y => (y - (x - C.r) * C.s - C.t) * u⁻¹ ^ 3
  have hu : u ≠ 0 := C.u.ne_zero
  have fg : ∀ x y, fx (gx x) = x ∧ fy (gx x) (gy x y) = y := fun x y => by
    dsimp [fx, fy, gx, gy]; constructor <;> (field_simp [hu]; ring)
  have gf : ∀ x y, gx (fx x) = x ∧ gy (fx x) (fy x y) = y := fun x y => by
    dsimp [fx, fy, gx, gy]; constructor <;> (field_simp [hu]; ring)
  have fyi : ∀ {x y₁ y₂}, fy x y₁ = fy x y₂ → y₁ = y₂ := fun {x _ _} h => by
    have := congrArg (gy (fx x)) h; rwa [(gf _ _).2, (gf _ _).2] at this
  have hn : ∀ x y, W.negY (fx x) (fy x y) = fy x (W'.negY x y) := fun x y => by
    simp only [W', fx, fy, u, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  have hs : ∀ {x₁ x₂ y₁ y₂}, W'.Equation x₁ y₁ → W'.Equation x₂ y₂ → ¬(x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂) →
      W.slope (fx x₁) (fx x₂) (fy x₁ y₁) (fy x₂ y₂) = u * W'.slope x₁ x₂ y₁ y₂ + C.s := by
    intro x₁ x₂ y₁ y₂ e₁ e₂ hxy
    by_cases hx : x₁ = x₂
    · subst hx; have hy : y₁ ≠ W'.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
      obtain rfl : y₁ = y₂ := Affine.Y_eq_of_Y_ne e₁ e₂ rfl hy
      have hfy : fy x₁ y₁ ≠ W.negY (fx x₁) (fy x₁ y₁) := fun h => hy (fyi (hn x₁ y₁ ▸ h))
      rw [slope_of_Y_ne rfl hfy, slope_of_Y_ne rfl hy,
        show fy x₁ y₁ - W.negY (fx x₁) (fy x₁ y₁) = u ^ 3 * (y₁ - W'.negY x₁ y₁) by rw [hn]; dsimp [fy]; ring]
      field_simp [hu, nz hy]; simp only [W', fx, fy, u, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    · have hfx : fx x₁ ≠ fx x₂ := fun h => hx (by rw [← (gf x₁ 0).1, h, (gf x₂ 0).1])
      rw [slope_of_X_ne hfx, slope_of_X_ne hx, show fx x₁ - fx x₂ = u ^ 2 * (x₁ - x₂) by dsimp [fx]; ring]
      dsimp only [fy]; field_simp [hu, nz hx]; ring
  have hX : ∀ x₁ x₂ ℓ, W.addX (fx x₁) (fx x₂) (u * ℓ + C.s) = fx (W'.addX x₁ x₂ ℓ) := fun x₁ x₂ ℓ => by
    simp only [W', fx, u, addX, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  have hY : ∀ x₁ x₂ y₁ ℓ, W.addY (fx x₁) (fx x₂) (fy x₁ y₁) (u * ℓ + C.s) = fy (W'.addX x₁ x₂ ℓ) (W'.addY x₁ x₂ y₁ ℓ) :=
    fun x₁ x₂ y₁ ℓ => by simp only [W', fx, fy, u, addY, negAddY, negY, addX, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  refine
    { toFun := fun
        | .zero => .zero
        | .some x y h => .some (fx x) (fy x y)
            (W.equation_iff_nonsingular.mp ((vc_eq_iff C W x y).mpr (W'.equation_iff_nonsingular.mpr h)))
      invFun := fun
        | .zero => .zero
        | .some x y h => .some (gx x) (gy x y)
            (W'.equation_iff_nonsingular.mp ((vc_eq_iff C W (gx x) (gy x y)).mp
              (by show W.Equation (fx (gx x)) (fy (gx x) (gy x y)); rwa [(fg x y).1, (fg x y).2, W.equation_iff_nonsingular])))
      left_inv := fun | .zero => rfl | .some x y _ => by simp [(gf x y).1, (gf x y).2]
      right_inv := fun | .zero => rfl | .some x y _ => by simp [(fg x y).1, (fg x y).2]
      map_add' := fun P Q => by
        cases P with
        | zero => rfl
        | some x₁ y₁ h₁ =>
          cases Q with
          | zero => rfl
          | some x₂ y₂ h₂ =>
            by_cases hxy : x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂
            · rw [add_of_Y_eq hxy.1 hxy.2, add_of_Y_eq (congrArg fx hxy.1) (by rw [hxy.1, hxy.2, hn])]; rfl
            · have hxy' : ¬(fx x₁ = fx x₂ ∧ fy x₁ y₁ = W.negY (fx x₂) (fy x₂ y₂)) := fun ⟨a, b⟩ => by
                have hx : x₁ = x₂ := by rw [← (gf x₁ 0).1, a, (gf x₂ 0).1]
                exact hxy ⟨hx, fyi (by rw [hx, hn] at b; exact b)⟩
              rw [add_some hxy, add_some hxy', Point.some.injEq, hs h₁.left h₂.left hxy, hX, hY]; exact ⟨rfl, rfl⟩ }

def fc (e₁ e₂ e₃ : F) : Affine F :=
  ⟨0, -(e₁ + e₂ + e₃), 0, e₁ * e₂ + e₂ * e₃ + e₃ * e₁, -(e₁ * e₂ * e₃)⟩

lemma fc_eq (e₁ e₂ e₃ x y : F) : (fc e₁ e₂ e₃).Equation x y ↔ y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
  rw [equation_iff]; simp only [fc]; constructor <;> (intro h; linear_combination h)

lemma fc_swap (e₁ e₂ e₃ : F) : fc e₁ e₂ e₃ = fc e₂ e₁ e₃ := by ext <;> simp only [fc] <;> ring

noncomputable def dFun [DecidableEq F] {e a b : F} (hea : e ≠ a) (heb : e ≠ b) : (fc e a b).Point → SqQ F
  | .zero => 1
  | .some x _ _ => if hx : x = e then mk (Units.mk0 ((e - a) * (e - b)) (mul_ne_zero (nz hea) (nz heb)))
      else mk (Units.mk0 (x - e) (nz hx))

lemma dFun_add [DecidableEq F] {e a b : F} (hea : e ≠ a) (heb : e ≠ b) (P Q : (fc e a b).Point) :
    dFun hea heb (P + Q) = dFun hea heb P * dFun hea heb Q := by
  let W := fc e a b; let qmk := QuotientGroup.mk (s := sqSub Fˣ)
  have hd : (e - a) * (e - b) ≠ 0 := mul_ne_zero (nz hea) (nz heb)
  have hsq : ∀ {u v w z : F} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0), u * v * w = z ^ 2 →
      qmk (Units.mk0 w hw) = qmk (Units.mk0 u hu) * qmk (Units.mk0 v hv) := fun {u v w z} hu hv hw h => by
    dsimp only [qmk]; rw [← mk_mul, QuotientGroup.eq]
    have hz : z ≠ 0 := fun h0 => mul_ne_zero (mul_ne_zero hu hv) hw (by rw [h, h0, zero_pow two_ne_zero])
    refine ⟨Units.mk0 (z / w) (div_ne_zero hz hw), Units.ext ?_⟩
    simp [powMonoidHom, val_inv_eq_inv_val]; field_simp [hw]; linear_combination -h
  have h2 : ∀ P, dFun hea heb P * dFun hea heb P = 1 := fun P => by
    cases P with
    | zero => exact mul_one 1
    | some x _ _ => dsimp only [dFun]; split_ifs <;> (rw [← mk_mul, eq_one_iff]; exact ⟨_, by rw [powMonoidHom_apply, sq]⟩)
  have hy0 : ∀ {y} (h : W.Nonsingular e y), y = 0 := fun h => sq_eq_zero_iff.mp (by simpa using (fc_eq e a b e _).mp h.1)
  have he1 : ∀ {x₁ y₁ x₂ y₂} (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂), x₁ = e → x₂ ≠ e →
      dFun hea heb (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = dFun hea heb (.some x₁ y₁ h₁) * dFun hea heb (.some x₂ y₂ h₂) := by
    intro x₁ y₁ x₂ y₂ h₁ h₂ hx1 hx2; subst x₁
    have hxy : ¬(e = x₂ ∧ y₁ = W.negY x₂ y₂) := fun ⟨h, _⟩ => hx2 h.symm
    rw [add_some hxy]; set x₃ := W.addX e x₂ (W.slope e x₂ y₁ y₂)
    have hp : (x₂ - e) * (x₃ - e) = (e - a) * (e - b) := by
      have hs : W.slope e x₂ y₁ y₂ = y₂ / (x₂ - e) := by
        rw [slope_of_X_ne hx2.symm, hy0 h₁]; field_simp [nz hx2, nz hx2.symm]; ring
      have h2y := (fc_eq e a b x₂ y₂).mp h₂.1
      dsimp only [x₃]; rw [hs]; simp only [addX, W, fc]; field_simp [nz hx2]; linear_combination h2y
    have hx3 : x₃ ≠ e := fun h => hd (by rw [← hp, h, sub_self, mul_zero])
    dsimp only [dFun]; rw [dif_neg hx3, dif_pos rfl, dif_neg hx2]
    exact hsq hd (nz hx2) (nz hx3) (by rw [mul_assoc, hp, sq])
  cases P with
  | zero => rw [← Point.zero_def, zero_add]; exact (one_mul _).symm
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rw [← Point.zero_def, add_zero]; exact (mul_one _).symm
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rcases hxy with ⟨rfl, hy⟩
        rw [add_of_Y_eq rfl hy, show dFun hea heb (.some x₁ y₁ h₁) = dFun hea heb (.some x₁ y₂ h₂) from rfl, h2]; rfl
      · by_cases hx1 : x₁ = e
        · subst x₁
          refine he1 h₁ h₂ rfl fun h => by subst h; exact hxy ⟨rfl, by simp [W, negY, fc, hy0 h₁, hy0 h₂]⟩
        · by_cases hx2 : x₂ = e
          · subst x₂; rw [add_comm, he1 h₂ h₁ rfl hx1, mul_comm]
          · set ℓ := W.slope x₁ x₂ y₁ y₂; set x₃ := W.addX x₁ x₂ ℓ; set y₃ := W.addY x₁ x₂ y₁ ℓ
            set P₁ : W.Point := .some x₁ y₁ h₁; set P₂ : W.Point := .some x₂ y₂ h₂
            let h₃ := nonsingular_add h₁ h₂ hxy; have ha : P₁ + P₂ = .some x₃ y₃ h₃ := add_some hxy
            by_cases hx3 : x₃ = e
            · have h1 := he1 ((nonsingular_neg x₃ y₃).mpr h₃) h₁ hx3 hx1
              have hneg : ∀ P : W.Point, dFun hea heb (-P) = dFun hea heb P := fun | .zero => rfl | .some _ _ _ => rfl
              rw [show Point.some x₃ (W.negY x₃ y₃) _ = -(P₁ + P₂) by rw [ha]; rfl,
                show -(P₁ + P₂) + P₁ = -P₂ by abel, hneg, hneg] at h1
              rw [← mul_one (dFun hea heb (P₁ + P₂)), ← h2 P₁, ← mul_assoc, ← h1, mul_comm]
            · rw [ha]; dsimp only [P₁, P₂, dFun]; rw [dif_neg hx1, dif_neg hx2, dif_neg hx3]
              refine hsq (nz hx1) (nz hx2) (nz hx3) (z := ℓ * (e - x₁) + y₁) ?_
              have hp := congrArg (eval e) (W.addPolynomial_slope h₁.1 h₂.1 hxy)
              dsimp only [ℓ, x₃] at hp ⊢
              simp only [Affine.addPolynomial, Affine.linePolynomial, Affine.polynomial, W, fc,
                eval_sub, eval_add, eval_mul, eval_pow, eval_neg, eval_X, eval_C] at hp ⊢
              linear_combination -hp

def eqE [DecidableEq F] {W₁ W₂ : Affine F} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by subst h; exact AddEquiv.refl _

lemma ker_dFun [DecidableEq F] [CharZero F] {e₁ e₂ e₃ : F} [(fc e₁ e₂ e₃).IsElliptic]
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h31 : e₃ ≠ e₁) (P : (fc e₁ e₂ e₃).Point)
    (h1 : dFun h12 h31.symm P = 1) (h2 : dFun h12.symm h23 (eqE (fc_swap e₁ e₂ e₃) P) = 1) :
    ∃ Q : (fc e₁ e₂ e₃).Point, (2 : ℕ) • Q = P := by
  let W := fc e₁ e₂ e₃
  cases P with
  | zero => exact ⟨0, nsmul_zero 2⟩
  | some x y hP =>
    have heq := (fc_eq e₁ e₂ e₃ x y).mp hP.1
    have hsq : ∀ {a : F} (ha : a ≠ 0), (mk (Units.mk0 a ha) : SqQ F) = 1 → ∃ w : F, w ^ 2 = a ∧ w ≠ 0 := fun ha h => by
      obtain ⟨u, hu⟩ := (eq_one_iff _).mp h; exact ⟨u, by simpa [powMonoidHom] using congrArg Units.val hu, u.ne_zero⟩
    have h2' : dFun h12.symm h23 (.some x y (fc_swap e₁ e₂ e₃ ▸ hP)) = 1 := by
      have hgen : ∀ {W₁ W₂ : Affine F} (h : W₁ = W₂) (a : W₁.Nonsingular x y) (b : W₂.Nonsingular x y),
          eqE h (.some x y a) = .some x y b := fun h _ _ => by subst h; rfl
      rwa [hgen (fc_swap e₁ e₂ e₃) hP (fc_swap e₁ e₂ e₃ ▸ hP)] at h2
    have hw : ∃ a b c : F, a ^ 2 = x - e₁ ∧ b ^ 2 = x - e₂ ∧ c ^ 2 = x - e₃ ∧ a * b * c = y := by
      by_cases hx1 : x = e₁
      · subst x; have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using heq)
        obtain ⟨u, hu, _⟩ := hsq (mul_ne_zero (nz h12) (nz h31.symm)) (by simpa [dFun] using h1)
        obtain ⟨b, hb, hne⟩ := hsq (nz h12) (by simpa [dFun, dif_neg h12] using h2')
        exact ⟨0, b, u / b, by ring, hb, by field_simp [hne]; linear_combination hu - (e₁ - e₃) * hb, by simp [hy]⟩
      · by_cases hx2 : x = e₂
        · subst x; have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using heq)
          obtain ⟨a, ha, hne⟩ := hsq (nz h12.symm) (by simpa [dFun, dif_neg h12.symm] using h1)
          obtain ⟨u, hu, _⟩ := hsq (mul_ne_zero (nz h12.symm) (nz h23)) (by simpa [dFun] using h2')
          exact ⟨a, 0, u / a, ha, by ring, by field_simp [hne]; linear_combination hu - (e₂ - e₃) * ha, by simp [hy]⟩
        · obtain ⟨a, ha, h1n⟩ := hsq (nz hx1) (by simpa [dFun, dif_neg hx1] using h1)
          obtain ⟨b, hb, h2n⟩ := hsq (nz hx2) (by simpa [dFun, dif_neg hx2] using h2')
          exact ⟨a, b, y / (a * b), ha, hb,
            by field_simp [h1n, h2n]; linear_combination heq - (x - e₂) * (x - e₃) * ha - a ^ 2 * (x - e₃) * hb,
            by field_simp [h1n, h2n]⟩
    obtain ⟨a, b, c, ha, hb, hc, habc⟩ := hw
    have hne : ∀ {u v r s : F}, u ^ 2 = x - r → v ^ 2 = x - s → r ≠ s → u + v ≠ 0 :=
      fun {u v _ _} hu hv hrs h0 => hrs (by linear_combination hu - hv - (u - v) * h0)
    let xQ := x + a * b + b * c + c * a; let yQ := (a + b) * (b + c) * (c + a)
    have hy : yQ ≠ 0 := mul_ne_zero (mul_ne_zero (hne ha hb h12) (hne hb hc h23)) (hne hc ha h31)
    have hns : W.Nonsingular xQ yQ := W.equation_iff_nonsingular.mp ((fc_eq _ _ _ _ _).mpr <| by
      dsimp only [xQ, yQ]; rw [show e₁ = x - a ^ 2 by linear_combination ha,
        show e₂ = x - b ^ 2 by linear_combination hb, show e₃ = x - c ^ 2 by linear_combination hc]; ring)
    have hyn : yQ ≠ W.negY xQ yQ := fun h0 => hy <| mul_left_cancel₀ two_ne_zero (by simp only [W, negY, fc] at h0; linear_combination h0)
    have hsl : W.slope xQ xQ yQ yQ = a + b + c := by
      rw [slope_of_Y_ne rfl hyn]; simp only [W, negY, fc, zero_mul, sub_zero]
      rw [show yQ - -yQ = 2 * yQ by ring, div_eq_iff (mul_ne_zero two_ne_zero hy)]
      dsimp only [xQ, yQ]; rw [show e₁ = x - a ^ 2 by linear_combination ha,
        show e₂ = x - b ^ 2 by linear_combination hb, show e₃ = x - c ^ 2 by linear_combination hc]; ring
    have hx : W.addX xQ xQ (W.slope xQ xQ yQ yQ) = x := by
      rw [hsl]; simp only [W, addX, fc]; dsimp only [xQ]
      rw [show e₁ = x - a ^ 2 by linear_combination ha, show e₂ = x - b ^ 2 by linear_combination hb,
        show e₃ = x - c ^ 2 by linear_combination hc]; ring
    refine ⟨.some xQ yQ hns, ?_⟩
    rw [two_nsmul, add_of_Y_ne hyn, Point.some.injEq]
    refine ⟨hx, ?_⟩
    rw [addY, negAddY, hx, hsl]; simp only [W, negY, fc, zero_mul, sub_zero]; dsimp only [xQ, yQ]; linear_combination habc

lemma dFun_mem_selmer {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [DecidableEq K]
    [Algebra R K] [IsFractionRing R K] {e a b : R}
    (hea : algebraMap R K e ≠ algebraMap R K a) (heb : algebraMap R K e ≠ algebraMap R K b)
    (S : Set (HeightOneSpectrum R))
    (hSa : ∀ v ∉ S, v.valuation K (algebraMap R K (e - a)) = 1)
    (hSb : ∀ v ∉ S, v.valuation K (algebraMap R K (e - b)) = 1)
    (P : (fc (algebraMap R K e) (algebraMap R K a) (algebraMap R K b)).Point) :
    dFun hea heb P ∈ selmerGroup (R := R) (K := K) (S := S) (n := 2) := by
  intro v hv
  have hsq : ∀ (u w : Kˣ), v.valuation K u = (v.valuation K w) ^ 2 → v.valuationOfNeZeroMod 2 (mk u) = 1 := fun u w h => by
    have hval : v.valuationOfNeZero u = v.valuationOfNeZero (w ^ 2) := by
      rw [← WithZero.coe_inj, v.valuationOfNeZero_eq, v.valuationOfNeZero_eq, val_pow_eq_pow_val, map_pow]; exact h
    rw [← (show v.valuationOfNeZeroMod 2 (mk (w ^ 2)) = 1 by rw [show (mk (w ^ 2) : SqQ K) = 1 from (eq_one_iff _).mpr ⟨w, rfl⟩, map_one])]
    exact congrArg (Int.quotientZMultiplesNatEquivZMod 2).toMultiplicative.toMonoidHom <| by
      change QuotientGroup.map _ _ v.valuationOfNeZero _ (mk' _ u) = QuotientGroup.map _ _ v.valuationOfNeZero _ (mk' _ (w ^ 2))
      rw [map_mk', map_mk', hval]
  cases P with
  | zero => exact map_one _
  | some x y hP =>
    let φ := algebraMap R K
    have hva : v.valuation K (φ e - φ a) = 1 := by rw [← map_sub]; exact hSa v hv
    have hvb : v.valuation K (φ e - φ b) = 1 := by rw [← map_sub]; exact hSb v hv
    by_cases hxe : x = φ e
    · subst hxe; dsimp only [dFun]; rw [dif_pos rfl]
      exact hsq _ 1 (by simp only [val_mk0, map_mul, Units.val_one, map_one, one_pow]; rw [← map_sub, ← map_sub, hSa v hv, hSb v hv, mul_one])
    · dsimp only [dFun]; rw [dif_neg hxe]; have heq := (fc_eq _ _ _ x y).mp hP.1
      by_cases hgt : 1 < v.valuation K x
      · have hm : ∀ z : R, v.valuation K (x - φ z) = v.valuation K x := fun z =>
          (v.valuation K).map_sub_eq_of_lt_left (lt_of_le_of_lt (v.valuation_le_one z) hgt)
        have hvy : (v.valuation K y) ^ 2 = (v.valuation K x) ^ 3 := by
          rw [← map_pow, heq, map_mul, map_mul, hm e, hm a, hm b, pow_succ, pow_two]
        have hx0 : x ≠ 0 := fun h0 => not_lt_of_ge (zero_le_one' _) (by rwa [h0, map_zero] at hgt)
        have hy0 : y ≠ 0 := fun h0 => by
          rw [h0, map_zero, zero_pow two_ne_zero] at hvy; exact ne_of_lt (pow_pos (lt_trans (zero_lt_one' _) hgt) 3) hvy
        refine hsq _ (Units.mk0 (y / x) (div_ne_zero hy0 hx0)) ?_
        simp only [val_mk0, map_div₀, div_pow, show v.valuation K (x - algebraMap R K e) = v.valuation K x from hm e, hvy]
        rw [eq_div_iff (pow_ne_zero 2 ((v.valuation K).ne_zero_iff.mpr hx0)), ← pow_succ']
      · rcases eq_or_lt_of_le ((v.valuation K).map_sub_le (le_of_not_gt hgt) (v.valuation_le_one e)) with h1 | hlt
        · exact hsq _ 1 (by simp [h1])
        · have hm : ∀ {z : R}, v.valuation K (φ e - φ z) = 1 → v.valuation K (x - φ z) = 1 := fun hz => by
            rw [show x - φ _ = (x - φ e) + (φ e - φ _) by ring, (v.valuation K).map_add_eq_of_lt_right (by rwa [hz]), hz]
          have hvy : (v.valuation K y) ^ 2 = v.valuation K (x - φ e) := by
            rw [← map_pow, heq, map_mul, map_mul, hm hva, hm hvb, mul_one, mul_one]
          have hy0 : y ≠ 0 := fun h0 => ((v.valuation K).ne_zero_iff.mpr (nz hxe)) (by rw [← hvy, h0, map_zero, zero_pow two_ne_zero])
          exact hsq _ (Units.mk0 y hy0) (by simpa [φ] using hvy.symm)

end Descent

theorem two_descent_selmer
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (hsplit : E.twoTorsionPolynomial.toPoly.Splits) :
    ∃ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite ∧
      ∃ f : E.Point →+ Additive (selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2) ×
          selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)),
        f.ker ≤ (nsmulAddMonoidHom (α := E.Point) 2).range := by
  set φ := algebraMap (𝓞 K) K; have hφ := IsFractionRing.injective (𝓞 K) K
  let p : K[X] := E.twoTorsionPolynomial.toPoly
  have hp : p = C 4 * X ^ 3 + C E.b₂ * X ^ 2 + C (2 * E.b₄) * X + C E.b₆ := by simp [p, twoTorsionPolynomial, Cubic.toPoly]
  have hd : p.natDegree = 3 := by rw [hp]; compute_degree!
  have hlc : p.leadingCoeff = 4 := by rw [leadingCoeff, hd, hp]; simp
  have hc : p.roots.card = 3 := by rw [← hsplit.natDegree_eq_card_roots, hd]
  obtain ⟨l, hl⟩ := Quotient.exists_rep p.roots
  have hln : l.length = 3 := by simpa [Multiset.coe_card, hc] using congrArg Multiset.card hl
  rcases l with _ | ⟨r₁, _ | ⟨r₂, _ | ⟨r₃, _ | _⟩⟩⟩ <;> simp at hln
  have hpr : C 4 * X ^ 3 + C E.b₂ * X ^ 2 + C (2 * E.b₄) * X + C E.b₆ =
      C 4 * X ^ 3 + C (-4 * (r₁ + r₂ + r₃)) * X ^ 2 + C (4 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁)) * X + C (-4 * (r₁ * r₂ * r₃)) := by
    have h : p = C 4 * (p.roots.map fun a => X - C a).prod := hlc ▸ hsplit.eq_prod_roots
    rw [← hp, h, ← hl]; simp [mul_assoc]; ring
  have hb₂ : E.b₂ = -4 * (r₁ + r₂ + r₃) := by
    have := congrArg (fun q : K[X] => q.coeff 2) hpr; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this; norm_num at this; linear_combination this
  have hb₄ : E.b₄ = 2 * (r₁ * r₂ + r₂ * r₃ + r₃ * r₁) := by
    have := congrArg (fun q : K[X] => q.coeff 1) hpr; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this; norm_num at this
    exact mul_left_cancel₀ two_ne_zero (by linear_combination this)
  have hb₆ : E.b₆ = -4 * (r₁ * r₂ * r₃) := by
    have := congrArg (fun q : K[X] => q.coeff 0) hpr; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this; norm_num at this; linear_combination this
  obtain ⟨⟨a₁, d₁⟩, hd₁⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) r₁
  obtain ⟨⟨a₂, d₂⟩, hd₂⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) r₂
  obtain ⟨⟨a₃, d₃⟩, hd₃⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) r₃
  let d : 𝓞 K := (d₁ : 𝓞 K) * (d₂ : 𝓞 K) * (d₃ : 𝓞 K)
  have hd_ne : φ d ≠ 0 := (map_ne_zero_iff _ hφ).mpr (mul_ne_zero (mul_ne_zero (nonZeroDivisors.coe_ne_zero d₁) (nonZeroDivisors.coe_ne_zero d₂)) (nonZeroDivisors.coe_ne_zero d₃))
  let e₁ : 𝓞 K := d * (a₁ * d₂ * d₃); let e₂ : 𝓞 K := d * (a₂ * d₁ * d₃); let e₃ : 𝓞 K := d * (a₃ * d₁ * d₂)
  have he₁ : φ e₁ = φ d ^ 2 * r₁ := by dsimp only at hd₁; simp only [e₁, d, map_mul]; linear_combination -φ d₁ * φ d₂ ^ 2 * φ d₃ ^ 2 * hd₁
  have he₂ : φ e₂ = φ d ^ 2 * r₂ := by dsimp only at hd₂; simp only [e₂, d, map_mul]; linear_combination -φ d₁ ^ 2 * φ d₂ * φ d₃ ^ 2 * hd₂
  have he₃ : φ e₃ = φ d ^ 2 * r₃ := by dsimp only at hd₃; simp only [e₃, d, map_mul]; linear_combination -φ d₁ ^ 2 * φ d₂ ^ 2 * φ d₃ * hd₃
  let C₁ : VariableChange K := ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩
  let C₂ : VariableChange K := ⟨(Units.mk0 (φ d) hd_ne)⁻¹, 0, 0, 0⟩
  let C := C₂ * C₁; let E' : Affine K := fc (φ e₁) (φ e₂) (φ e₃)
  have hCE : (C • E).toAffine = E' := by
    have hW₁ : C₁ • (E : WeierstrassCurve K) = fc r₁ r₂ r₃ := by
      rw [WeierstrassCurve.b₂] at hb₂; rw [WeierstrassCurve.b₄] at hb₄; rw [WeierstrassCurve.b₆] at hb₆
      ext; all_goals (simp only [variableChange_def, C₁, fc, inv_one, Units.val_one]; field_simp)
      · ring
      · linear_combination hb₂
      · ring
      · linear_combination hb₄
      · linear_combination hb₆
    have hW₂ : C • (E : WeierstrassCurve K) = E' := by
      rw [show C • (E : WeierstrassCurve K) = C₂ • (C₁ • (E : WeierstrassCurve K)) from mul_smul C₂ C₁ _, hW₁]
      ext <;> simp [variableChange_def, C₂, E', fc, he₁, he₂, he₃] <;> ring
    exact congrArg WeierstrassCurve.toAffine hW₂
  have hE' : E'.IsElliptic := hCE ▸ (inferInstance : (C • E).toAffine.IsElliptic)
  have hΔ : 16 * (φ e₁ - φ e₂) ^ 2 * (φ e₂ - φ e₃) ^ 2 * (φ e₃ - φ e₁) ^ 2 ≠ 0 := by
    have := hE'.isUnit.ne_zero; simp only [Δ, b₂, b₄, b₆, b₈, E', fc] at this; convert this using 1; ring
  have h12 : φ e₁ ≠ φ e₂ := fun h => hΔ (by simp [h])
  have h23 : φ e₂ ≠ φ e₃ := fun h => hΔ (by simp [h])
  have h31 : φ e₃ ≠ φ e₁ := fun h => hΔ (by simp [h])
  let D : 𝓞 K := (e₁ - e₂) * (e₂ - e₃) * (e₃ - e₁)
  have hD_ne : φ D ≠ 0 := by simp only [D, map_mul, map_sub]; exact mul_ne_zero (mul_ne_zero (nz h12) (nz h23)) (nz h31)
  let S := HeightOneSpectrum.Support (𝓞 K) (φ D)⁻¹
  have hDu : ∀ v ∉ S, v.valuation K (φ D) = 1 := fun v hv => le_antisymm (v.valuation_le_one D) <| by
    have hle : (v.valuation K (φ D))⁻¹ ≤ 1 := by simpa only [map_inv₀] using le_of_not_gt (show ¬1 < v.valuation K (φ D)⁻¹ from hv)
    calc (1 : WithZero (Multiplicative ℤ)) = v.valuation K (φ D) * (v.valuation K (φ D))⁻¹ :=
          (mul_inv_cancel₀ ((v.valuation K).ne_zero_iff.mpr hD_ne)).symm
      _ ≤ v.valuation K (φ D) * 1 := by gcongr
      _ = v.valuation K (φ D) := mul_one _
  have hfac : ∀ {x y : 𝓞 K}, x * y = D → ∀ v ∉ S, v.valuation K (φ x) = 1 := fun {x y} hxy v hv => by
    have h1 : v.valuation K (φ x) * v.valuation K (φ y) = 1 := by rw [← map_mul, ← map_mul, hxy]; exact hDu v hv
    by_contra hne
    exact ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (v.valuation_le_one y)) (lt_of_le_of_ne (v.valuation_le_one x) hne)) h1
  have hv12 := hfac (x := e₁ - e₂) (y := (e₂ - e₃) * (e₃ - e₁)) (by dsimp [D]; ring)
  have hv23 := hfac (x := e₂ - e₃) (y := (e₁ - e₂) * (e₃ - e₁)) (by dsimp [D]; ring)
  have hv31 := hfac (x := e₃ - e₁) (y := (e₁ - e₂) * (e₂ - e₃)) (by dsimp [D]; ring)
  have hv13 : ∀ v ∉ S, v.valuation K (φ (e₁ - e₃)) = 1 := fun v hv => by rw [← neg_sub, map_neg, Valuation.map_neg]; exact hv31 v hv
  have hv21 : ∀ v ∉ S, v.valuation K (φ (e₂ - e₁)) = 1 := fun v hv => by rw [← neg_sub, map_neg, Valuation.map_neg]; exact hv12 v hv
  let Sel := selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2)
  let sw := eqE (fc_swap (φ e₁) (φ e₂) (φ e₃))
  let ψ₁ : E'.Point → Sel := fun P => ⟨dFun h12 h31.symm P, dFun_mem_selmer h12 h31.symm S hv12 hv13 P⟩
  let ψ₂ : E'.Point → Sel := fun P => ⟨dFun h12.symm h23 (sw P), dFun_mem_selmer h12.symm h23 S hv21 hv23 (sw P)⟩
  let f' : E'.Point →+ Additive (Sel × Sel) :=
    { toFun := fun P => Additive.ofMul (ψ₁ P, ψ₂ P)
      map_zero' := congrArg Additive.ofMul <| Prod.ext (Subtype.ext rfl) (Subtype.ext (by change dFun h12.symm h23 (sw 0) = 1; rw [map_zero]; rfl))
      map_add' := fun P Q => congrArg Additive.ofMul <| Prod.ext (Subtype.ext (dFun_add h12 h31.symm P Q))
        (Subtype.ext (by change dFun h12.symm h23 (sw (P + Q)) = dFun h12.symm h23 (sw P) * dFun h12.symm h23 (sw Q); rw [map_add, dFun_add])) }
  let iso : E'.Point ≃+ E.Point := (eqE hCE.symm).trans (vcAddEquiv C E)
  refine ⟨S, HeightOneSpectrum.Support.finite (𝓞 K) (φ D)⁻¹, f'.comp iso.symm.toAddMonoidHom, fun P hP => ?_⟩
  have hp : (ψ₁ (iso.symm P), ψ₂ (iso.symm P)) = (1, 1) := Additive.ofMul.injective hP
  obtain ⟨Q', hQ'⟩ := ker_dFun h12 h23 h31 (iso.symm P)
    (congrArg (fun p : Sel × Sel => p.1.1) hp) (congrArg (fun p : Sel × Sel => p.2.1) hp)
  exact ⟨iso Q', by change (2 : ℕ) • iso Q' = P; rw [← map_nsmul, hQ', iso.apply_symm_apply]⟩

end OMA_S14

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1.H2 :=
  fun K _ _ _ E _ hsplit => OMA_S14.two_descent_selmer K E hsplit
