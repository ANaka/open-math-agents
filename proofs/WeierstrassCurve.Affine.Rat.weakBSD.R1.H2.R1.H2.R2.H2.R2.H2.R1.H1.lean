import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
Ultra-compact Monsky 2-descent bound on `Sha(E_n/ℚ)[2]` for congruent number curves
`E_n : y² = x³ - n² x` where `n = ∏_{p ∈ S} p` with all `p ∈ S` prime and `p ≡ 3 (mod 8)`.
-/

namespace OMA_Monsky

open AlgebraicClosure (isAlgebraic isAlgClosed)
open CategoryTheory ContinuousCohomology ContRepresentation IsDedekindDomain Limits
  NumberField Polynomial TopRep WeierstrassCurve WeierstrassCurve.Affine
open Classical (choose choose_spec)
open ConcreteCategory (congr_hom bijective_of_isIso)
open IntermediateField (adjoin subset_adjoin fixingSubgroup_isOpen le_normalClosure
  finiteDimensional_adjoin normalClosure fixedField mem_bot)
open Units (val_inv_eq_inv_val val_mul val_pow_eq_pow_val)
open scoped Classical nonZeroDivisors

abbrev AC (F : Type) [Field F] := AlgebraicClosure F
abbrev Gal (F : Type) [Field F] := Field.absoluteGaloisGroup F
noncomputable abbrev gMap {F₁ F₂ : Type} [Field F₁] [Field F₂] (f : F₁ →+* F₂) :=
  Field.absoluteGaloisGroup.map f

/- Section 1: `VariableChange` invariance of `Sha[2]` over any number field `K` -/

section VariableChange

variable {F : Type*} [Field F]

abbrev tx (C : VariableChange F) (x : F) : F := (C.u : F) ^ 2 * x + C.r
abbrev ty (C : VariableChange F) (x y : F) : F := (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t

lemma vc_eq_iff (W : Affine F) (C : VariableChange F) (x y : F) :
    W.Equation (tx C x) (ty C x y) ↔ (C • W).Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff']
  have hrel : ty C x y ^ 2 + W.a₁ * tx C x * ty C x y + W.a₃ * ty C x y -
      (tx C x ^ 3 + W.a₂ * tx C x ^ 2 + W.a₄ * tx C x + W.a₆) =
      (C.u : F) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [tx, ty, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  change _ = 0 ↔ _ = 0; rw [hrel, mul_eq_zero, or_iff_right (pow_ne_zero 6 hu)]

lemma vc_ns_iff (W : Affine F) [W.IsElliptic] (C : VariableChange F) (x y : F) :
    W.Nonsingular (tx C x) (ty C x y) ↔ (C • W).Nonsingular x y := by
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular]; exact vc_eq_iff W C x y

lemma vc_negY (W : Affine F) (C : VariableChange F) (x y : F) :
    W.negY (tx C x) (ty C x y) = ty C x ((C • W).negY x y) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [tx, ty, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring

lemma vc_slope (W : Affine F) (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).Equation x₁ y₁) (h₂ : (C • W).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂)) :
    W.slope (tx C x₁) (tx C x₂) (ty C x₁ y₁) (ty C x₂ y₂) = (C.u : F) * (C • W).slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := (Y_eq_of_X_eq h₁ h₂ rfl).resolve_right hy
    subst hy12
    have hden : y₁ - (C • W).negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    set D := 2 * (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * (W.a₁ + 2 * C.s) * x₁ + (W.a₃ + C.r * W.a₁ + 2 * C.t)
    have h2 : y₁ - (C • W).negY x₁ y₁ = D / (C.u : F) ^ 3 := by
      simp only [D, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    have hd : D ≠ 0 := fun h0 => hden (by rw [h2, h0, zero_div])
    have hy' : ty C x₁ y₁ ≠ W.negY (tx C x₁) (ty C x₁ y₁) := fun heq => hden <| by
      rw [vc_negY] at heq
      exact (mul_eq_zero.mp (show (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₁) = 0 by
        simp only [ty] at heq; linear_combination heq)).resolve_left (pow_ne_zero 3 hu)
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy, vc_negY, h2]
    have h1 : ty C x₁ y₁ - ty C x₁ ((C • W).negY x₁ y₁) = D := by
      simp only [D, ty, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    have h3 : 3 * tx C x₁ ^ 2 + 2 * W.a₂ * tx C x₁ + W.a₄ - W.a₁ * ty C x₁ y₁ =
        (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) + C.s * D := by
      simp only [D, tx, ty, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    rw [h1, h3]; field_simp [hu, hd]
  · have hx' : tx C x₁ ≠ tx C x₂ := fun heq => hx <| sub_eq_zero.mp <|
      (mul_eq_zero.mp (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at heq; linear_combination heq)).resolve_left (pow_ne_zero 2 hu)
    rw [slope_of_X_ne hx', slope_of_X_ne hx, show tx C x₁ - tx C x₂ = (C.u : F) ^ 2 * (x₁ - x₂) by simp only [tx]; ring]
    simp only [ty]; field_simp [hu, sub_ne_zero.mpr hx]; ring

noncomputable def vcPointHom (W : Affine F) [W.IsElliptic] (C : VariableChange F) :
    (C • W).Point →+ W.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (tx C x) (ty C x y) ((vc_ns_iff W C x y).mpr h)
  map_zero' := rfl
  map_add' P Q := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => simp only [← Point.zero_def, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp only [← Point.zero_def, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂
        · rcases hxy with ⟨rfl, rfl⟩
          rw [Point.add_of_Y_eq rfl rfl, Point.add_of_Y_eq rfl (vc_negY W C x₁ y₂).symm]; rfl
        · have hxy' : ¬(tx C x₁ = tx C x₂ ∧ ty C x₁ y₁ = W.negY (tx C x₂) (ty C x₂ y₂)) := by
            rintro ⟨hx, hy⟩
            have hx' : x₁ = x₂ := sub_eq_zero.mp <| (mul_eq_zero.mp
              (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at hx; linear_combination hx)).resolve_left (pow_ne_zero 2 hu)
            subst hx'; rw [vc_negY] at hy
            exact hxy ⟨rfl, sub_eq_zero.mp <| (mul_eq_zero.mp
              (show (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₂) = 0 by
                simp only [ty] at hy; linear_combination hy)).resolve_left (pow_ne_zero 3 hu)⟩
          rw [Point.add_some hxy, Point.add_some hxy']
          dsimp only; rw [Point.some.injEq, vc_slope W C h₁.1 h₂.1 hxy]
          set m := (C • W).slope x₁ x₂ y₁ y₂
          have hX : tx C ((C • W).addX x₁ x₂ m) = W.addX (tx C x₁) (tx C x₂) ((C.u : F) * m + C.s) := by
            simp only [tx, addX, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
          refine ⟨hX, ?_⟩
          rw [addY, addY, ← hX, show W.negAddY (tx C x₁) (tx C x₂) (ty C x₁ y₁) ((C.u : F) * m + C.s) =
            ty C ((C • W).addX x₁ x₂ m) ((C • W).negAddY x₁ x₂ y₁ m) by simp only [negAddY, ← hX, tx, ty]; ring, vc_negY]

noncomputable def vcPointMap (W₁ W₂ : Affine F) [W₁.IsElliptic] (C : VariableChange F) (hW : C • W₁ = W₂) :
    W₂.Point →+ W₁.Point := hW ▸ vcPointHom W₁ C

lemma vcPointMap_some (W₁ W₂ : Affine F) [W₁.IsElliptic] (C : VariableChange F) (hW : C • W₁ = W₂)
    (x y : F) (h : W₂.Nonsingular x y) :
    vcPointMap W₁ W₂ C hW (.some x y h) = .some (tx C x) (ty C x y) ((vc_ns_iff W₁ C x y).mpr (hW ▸ h)) := by
  subst hW; rfl

noncomputable def vcTopRepHom {K : Type} [Field K] (E₁ E₂ : Affine K) [E₁.IsElliptic] [E₂.IsElliptic]
    (C : VariableChange K) (hC : C • E₁ = E₂) :
    E₂.galoisRepresentation ⟶ E₁.galoisRepresentation := by
  have : (E₁⁄(AC K)).IsElliptic :=
    ⟨by change IsUnit (E₁.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E₁.isUnit_Δ.map _⟩
  let CK := C.baseChange (AC K)
  have hsmul : CK • (E₁⁄(AC K)) = E₂⁄(AC K) :=
    (WeierstrassCurve.map_variableChange E₁ C _).trans (congrArg (·⁄(AC K)) hC)
  let A := E₂.galoisRepresentation; let B := E₁.galoisRepresentation
  let e0 := vcPointMap (E₁⁄(AC K)) (E₂⁄(AC K)) CK hsmul
  let e : A →+ B := ⟨⟨e0, e0.map_zero⟩, e0.map_add⟩
  have : DiscreteTopology A := ⟨rfl⟩
  let fCLM : A →L[ℤ] B := ⟨e.toIntLinearMap, continuous_of_discreteTopology⟩
  refine ConcreteCategory.ofHom (C := TopRep ℤ (Gal K)) (X := A) (Y := B) ⟨fCLM, fun σ => ?_⟩
  ext P; cases P with
  | zero => change e0 (Point.map σ.toAlgHom 0) = Point.map σ.toAlgHom (e0 0); rw [map_zero, map_zero, map_zero]
  | some x y h =>
    let φ : AC K →ₐ[K] AC K := σ.toAlgHom
    change e0 (Point.map φ (.some x y h)) = Point.map φ (e0 (.some x y h))
    have h1 := vcPointMap_some (E₁⁄(AC K)) (E₂⁄(AC K)) CK hsmul x y h
    dsimp only [e0]; rw [Point.map_some, vcPointMap_some, h1, Point.map_some, Point.some.injEq]
    simp only [tx, ty, map_add, map_mul, map_pow, show φ (CK.u : AC K) = (CK.u : AC K) from φ.commutes (C.u : K),
      show φ CK.r = CK.r from φ.commutes C.r, show φ CK.s = CK.s from φ.commutes C.s,
      show φ CK.t = CK.t from φ.commutes C.t, and_self]

lemma vcTopRepHom_some {K : Type} [Field K] (E₁ E₂ : Affine K) [E₁.IsElliptic] [E₂.IsElliptic]
    (C : VariableChange K) (hC : C • E₁ = E₂) (x y : AC K) (h : (E₂⁄(AC K)).Nonsingular x y) :
    ∃ h', (vcTopRepHom E₁ E₂ C hC).hom (Point.some x y h : E₂.galoisRepresentation) =
      Point.some (tx (C.baseChange (AC K)) x) (ty (C.baseChange (AC K)) x y) h' := by
  have : (E₁⁄(AC K)).IsElliptic :=
    ⟨by change IsUnit (E₁.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E₁.isUnit_Δ.map _⟩
  exact ⟨_, vcPointMap_some (E₁⁄(AC K)) (E₂⁄(AC K)) (C.baseChange (AC K))
    ((WeierstrassCurve.map_variableChange E₁ C _).trans (congrArg (·⁄(AC K)) hC)) x y h⟩

def resIdHom {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X Y : TopRep ℤ H} (u : X ⟶ Y) :
    TopRep.res (ContinuousMonoidHom.id H : H →* H) X ⟶ Y :=
  ConcreteCategory.ofHom (C := TopRep ℤ H) (X := TopRep.res (ContinuousMonoidHom.id H : H →* H) X) (Y := Y) u.hom

lemma sha2_inj_of_vc {K : Type} [Field K] [NumberField K] (E₁ E₂ : Affine K) [E₁.IsElliptic]
    (C : VariableChange K) (hC : C • E₁ = E₂) :
    ∃ ι : {x : E₂.tateShafarevich // (2 : ℕ) • x = 0} → {x : E₁.tateShafarevich // (2 : ℕ) • x = 0},
      Function.Injective ι := by
  subst hC
  have : (C • E₁).IsElliptic := inferInstance
  let f := vcTopRepHom E₁ (C • E₁) C rfl
  let g := vcTopRepHom (C • E₁) E₁ C⁻¹ (inv_smul_smul C E₁)
  have hgf : ∀ P : (C • E₁).galoisRepresentation, g.hom (f.hom P) = P := fun P => by
    cases P with
    | zero => change g.hom (f.hom 0) = 0; simp
    | some x y h =>
      obtain ⟨h1, hh1⟩ := vcTopRepHom_some E₁ (C • E₁) C rfl x y h
      obtain ⟨h2, hh2⟩ := vcTopRepHom_some (C • E₁) E₁ C⁻¹ (inv_smul_smul C E₁) _ _ h1
      rw [hh1, hh2]; refine (Point.some.injEq _ _ _ _ _ _).mpr ?_
      let CK := C.baseChange (AC K)
      have hinv : C⁻¹.baseChange (AC K) = CK⁻¹ := (VariableChange.mapHom _).map_inv C
      change tx (C⁻¹.baseChange (AC K)) (tx CK x) = x ∧
        ty (C⁻¹.baseChange (AC K)) (tx CK x) (ty CK x y) = y
      rw [hinv, VariableChange.inv_def]; simp only [tx, ty, val_inv_eq_inv_val]
      constructor <;> (field_simp [CK.u.ne_zero]; ring)
  let F1 := ContinuousCohomology.map (ContinuousMonoidHom.id (Gal K)) (resIdHom f) 1
  let G1 := ContinuousCohomology.map (ContinuousMonoidHom.id (Gal K)) (resIdHom g) 1
  have hGF : CategoryStruct.comp F1 G1 = 𝟙 _ := by
    rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_id]; congr 1; ext P; exact hgf P
  have hsha : ∀ x : (C • E₁).tateShafarevich, F1.hom x.1 ∈ E₁.tateShafarevich := fun x => by
    have hnat : ∀ (L : Type) [Field L] [Algebra K L],
        (ContinuousCohomology.map (gMap (algebraMap K L)) (𝟙 _) 1).hom x.1 = 0 →
        (ContinuousCohomology.map (gMap (algebraMap K L)) (𝟙 _) 1).hom (F1.hom x.1) = 0 := fun L _ _ hx0 => by
      let φ := gMap (algebraMap K L)
      have hcomm : CategoryStruct.comp F1 (ContinuousCohomology.map φ (𝟙 _) 1) =
          CategoryStruct.comp (ContinuousCohomology.map φ (𝟙 _) 1)
            (ContinuousCohomology.map (ContinuousMonoidHom.id _) (resIdHom ((resFunctor (φ : Gal L →* Gal K)).map f)) 1) := by
        rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]; congr 1
      have hc := congr_hom hcomm x.1; simp only [ConcreteCategory.comp_apply] at hc; rw [hc, hx0, map_zero]
    exact ⟨(mem_tateShafarevich _ _ _ _).mpr fun v => hnat v.Completion ((mem_tateShafarevich _ _ _ _).mp x.2.1 v),
      (mem_tateShafarevich _ _ _ _).mpr fun v => hnat (v.adicCompletion K) ((mem_tateShafarevich _ _ _ _).mp x.2.2 v)⟩
  refine ⟨fun x => ⟨⟨F1.hom x.1.1, hsha x.1⟩, Subtype.ext (by
    change (2 : ℕ) • F1.hom x.1.1 = 0
    rw [← map_nsmul, show (2 : ℕ) • x.1.1 = 0 from congrArg Subtype.val x.2, map_zero])⟩,
    fun x₁ x₂ h12 => Subtype.ext (Subtype.ext ?_)⟩
  have h1 := congr_hom hGF x₁.1.1; have h2 := congr_hom hGF x₂.1.1
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h1 h2
  exact h1.symm.trans ((congrArg G1.hom (congrArg (fun z => z.1.1) h12)).trans h2)

end VariableChange

/- Section 2: Explicit 2-descent algebra on `E_n : y² = x³ - n² x` -/

section CongruentModel

def modelF (F : Type*) [Field F] (n : ℕ) : Affine F := ⟨0, 0, 0, -((n : F) ^ 2), 0⟩

lemma modelF_isElliptic {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : n ≠ 0) :
    (modelF F n).IsElliptic := by
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have hΔ : (modelF F n).Δ = 64 * (n : F) ^ 6 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, modelF]; ring
  rw [hΔ]; exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hnF)

lemma modelF_eq {F : Type*} [Field F] (n : ℕ) (x y : F) :
    (modelF F n).Equation x y ↔ y ^ 2 = x ^ 3 - (n : F) ^ 2 * x := by
  rw [equation_iff']; simp only [modelF]; constructor <;> (intro h; linear_combination h)

lemma modelF_ns {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : n ≠ 0) (x y : F) :
    (modelF F n).Nonsingular x y ↔ y ^ 2 = x ^ 3 - (n : F) ^ 2 * x := by
  have := modelF_isElliptic (F := F) hn
  rw [← equation_iff_nonsingular, modelF_eq]

lemma modelF_negY {F : Type*} [Field F] (n : ℕ) (x y : F) : (modelF F n).negY x y = -y := by
  simp [negY, modelF]

lemma modelF_two_torsion {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : n ≠ 0)
    (T : (modelF F n).Point) (hT : (2 : ℕ) • T = 0) :
    T = 0 ∨ (∃ h, T = .some 0 0 h) ∨ (∃ h, T = .some (n : F) 0 h) ∨ (∃ h, T = .some (-(n : F)) 0 h) := by
  cases T with
  | zero => exact Or.inl rfl
  | some x y h =>
    have hy0 : y = 0 := by
      have hadd : Point.some x y h + Point.some x y h = 0 := by simpa [two_nsmul] using hT
      by_contra hne
      have hne' : ¬(x = x ∧ y = (modelF F n).negY x y) := by
        rw [modelF_negY]; rintro ⟨_, hneg⟩; exact hne (by linear_combination hneg / 2)
      rw [Point.add_some hne'] at hadd; cases hadd
    subst hy0
    have hfac : x * (x - (n : F)) * (x + (n : F)) = 0 := by
      have heq := (modelF_ns hn x 0).mp h; linear_combination -heq
    rcases mul_eq_zero.mp hfac with h1 | h3
    · rcases mul_eq_zero.mp h1 with rfl | h2
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
      · obtain rfl := sub_eq_zero.mp h2; exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
    · obtain rfl := eq_neg_of_add_eq_zero_left h3; exact Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))

lemma modelF_surj_two {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {n : ℕ} (hn : n ≠ 0)
    (P : (modelF F n).Point) : ∃ Q : (modelF F n).Point, (2 : ℕ) • Q = P := by
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some xP yP hP =>
    have heqP : yP ^ 2 = xP ^ 3 - (n : F) ^ 2 * xP := (modelF_ns hn xP yP).mp hP
    let f : F[X] := X ^ 4 - C (4 * xP) * X ^ 3 + C (2 * (n : F) ^ 2) * X ^ 2 +
      C (4 * xP * (n : F) ^ 2) * X + C ((n : F) ^ 4)
    have hfdeg : f.degree ≠ 0 := fun h0 => by
      have hc : f.coeff 4 = 1 := by
        simp only [f, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
        norm_num
      have hcz : f.coeff 4 = 0 := by
        rw [Polynomial.eq_C_of_degree_eq_zero h0, coeff_C]; simp
      exact one_ne_zero (hc.symm.trans hcz)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hfdeg
    have hxf : (x ^ 2 + (n : F) ^ 2) ^ 2 = 4 * xP * (x ^ 3 - (n : F) ^ 2 * x) := by
      have h0 : f.eval x = 0 := hx
      simp only [f, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at h0
      linear_combination h0
    obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - (n : F) ^ 2 * x) (by decide : 0 < 2)
    have hy₀_ne : y₀ ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero] at hy₀
      have hx2 : x ^ 2 + (n : F) ^ 2 = 0 := sq_eq_zero_iff.mp (by rw [hxf, ← hy₀, mul_zero])
      have hcub : x * (x ^ 2 - (n : F) ^ 2) = 0 := by linear_combination -hy₀
      rcases mul_eq_zero.mp hcub with rfl | hxm
      · exact hnF (sq_eq_zero_iff.mp (by linear_combination hx2))
      · exact hnF (sq_eq_zero_iff.mp (by linear_combination (hx2 - hxm) / 2))
    have h2y₀ : 2 * y₀ ≠ 0 := mul_ne_zero two_ne_zero hy₀_ne
    have hdouble : ∀ y : F, y ^ 2 = x ^ 3 - (n : F) ^ 2 * x → y ≠ 0 →
        ∃ hy h', (2 : ℕ) • (Point.some x y hy : (modelF F n).Point) =
          Point.some xP (-(3 * x ^ 2 - (n : F) ^ 2) / (2 * y) * (xP - x) - y) h' := fun y hy hyne => by
      have hns : (modelF F n).Nonsingular x y := (modelF_ns hn x y).mpr hy
      have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hyne
      have hne : ¬(x = x ∧ y = (modelF F n).negY x y) := by
        rw [modelF_negY]; rintro ⟨_, hneg⟩; exact hyne (by linear_combination hneg / 2)
      have hsl : (modelF F n).slope x x y y = (3 * x ^ 2 - (n : F) ^ 2) / (2 * y) := by
        rw [slope_of_Y_ne rfl (fun h => hne ⟨rfl, h⟩), modelF_negY]; simp only [modelF]
        field_simp [h2y]; ring
      have hx2 : (modelF F n).addX x x ((modelF F n).slope x x y y) = xP := by
        rw [addX, hsl]; simp only [modelF]; field_simp [h2y]
        linear_combination -(8 * x + 4 * xP) * hy + hxf
      have hy2 : (modelF F n).addY x x y ((modelF F n).slope x x y y) =
          -(3 * x ^ 2 - (n : F) ^ 2) / (2 * y) * (xP - x) - y := by
        rw [addY, negAddY, modelF_negY, hx2, hsl]; ring
      have hns2 : (modelF F n).Nonsingular xP (-(3 * x ^ 2 - (n : F) ^ 2) / (2 * y) * (xP - x) - y) := by
        have h := nonsingular_add hns hns hne; rwa [hx2, hy2] at h
      exact ⟨hns, hns2, by rw [two_nsmul, Point.add_some hne, Point.some.injEq]; exact ⟨hx2, hy2⟩⟩
    obtain ⟨hy, h', h2Q⟩ := hdouble y₀ hy₀ hy₀_ne
    set y₁ := -(3 * x ^ 2 - (n : F) ^ 2) / (2 * y₀) * (xP - x) - y₀
    have hy1_sq : y₁ ^ 2 = yP ^ 2 := by rw [(modelF_ns hn xP y₁).mp h', heqP]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy1_sq with h1 | h1
    · exact ⟨Point.some x y₀ hy, h2Q.trans ((Point.some.injEq _ _ _ _ _ _).mpr ⟨rfl, h1⟩)⟩
    · obtain ⟨hy', h'', h2Q'⟩ := hdouble (-y₀) (by rw [neg_sq]; exact hy₀) (neg_ne_zero.mpr hy₀_ne)
      refine ⟨Point.some x (-y₀) hy', h2Q'.trans ((Point.some.injEq _ _ _ _ _ _).mpr ⟨rfl, ?_⟩)⟩
      have hneg : -(3 * x ^ 2 - (n : F) ^ 2) / (2 * -y₀) * (xP - x) - -y₀ = -y₁ := by
        dsimp only [y₁]; field_simp [h2y₀]; ring
      rw [hneg, h1, neg_neg]

noncomputable def χ₁ {F : Type*} [Field F] {W : Affine F} (P : W.Point) : ℤˣ :=
  match P with | .some x _ _ => if x = 0 then 1 else -1 | .zero => 1

noncomputable def χ₂ {F : Type*} [Field F] {W : Affine F} (n : ℕ) (P : W.Point) : ℤˣ :=
  match P with | .some x _ _ => if x = (n : F) then 1 else -1 | .zero => 1

lemma two_torsion_add {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : n ≠ 0)
    (h0 : (modelF F n).Nonsingular 0 0) (hp : (modelF F n).Nonsingular (n : F) 0)
    (hm : (modelF F n).Nonsingular (-(n : F)) 0) :
    Point.some 0 0 h0 + Point.some (n : F) 0 hp = Point.some (-(n : F)) 0 hm ∧
    Point.some 0 0 h0 + Point.some (-(n : F)) 0 hm = Point.some (n : F) 0 hp ∧
    Point.some (n : F) 0 hp + Point.some (-(n : F)) 0 hm = Point.some 0 0 h0 := by
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h2n : (n : F) ≠ -(n : F) := fun h => hnF (by linear_combination h / 2)
  have add_roots : ∀ {a b : F} (ha : (modelF F n).Nonsingular a 0) (hb : (modelF F n).Nonsingular b 0)
      (hab : a ≠ b) (hc : (modelF F n).Nonsingular (-(a + b)) 0),
      Point.some a 0 ha + Point.some b 0 hb = Point.some (-(a + b)) 0 hc := fun {a b} ha hb hab hc => by
    have hne : ¬(a = b ∧ (0 : F) = (modelF F n).negY b 0) := fun h => hab h.1
    rw [Point.add_some hne, Point.some.injEq]
    have hsl : (modelF F n).slope a b 0 0 = 0 := by rw [slope_of_X_ne hab, sub_self, zero_div]
    constructor
    · rw [addX, hsl]; simp [modelF]; ring
    · rw [addY, negAddY, modelF_negY, hsl]; ring
  refine ⟨?_, ?_, ?_⟩
  · simpa using add_roots h0 hp hnF.symm (by simpa using hm)
  · simpa using add_roots h0 hm (neg_ne_zero.mpr hnF).symm (by simpa using hp)
  · simpa using add_roots hp hm h2n (by simpa using h0)

lemma χ₁_add {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : n ≠ 0) {T₁ T₂ : (modelF F n).Point}
    (h1 : (2 : ℕ) • T₁ = 0) (h2 : (2 : ℕ) • T₂ = 0) : χ₁ (T₁ + T₂) = χ₁ T₁ * χ₁ T₂ := by
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hneg : -(n : F) ≠ 0 := neg_ne_zero.mpr hnF
  have h0 : (modelF F n).Nonsingular 0 0 := (modelF_ns hn 0 0).mpr (by ring)
  have hp : (modelF F n).Nonsingular (n : F) 0 := (modelF_ns hn (n : F) 0).mpr (by ring)
  have hm : (modelF F n).Nonsingular (-(n : F)) 0 := (modelF_ns hn (-(n : F)) 0).mpr (by ring)
  obtain ⟨h0p, h0m, hpm⟩ := two_torsion_add hn h0 hp hm
  have hself : ∀ {a : F} (h₁ h₂ : (modelF F n).Nonsingular a 0), Point.some a 0 h₁ + Point.some a 0 h₂ = 0 :=
    fun _ _ => Point.add_of_Y_eq rfl (by rw [modelF_negY, neg_zero])
  rcases modelF_two_torsion hn T₁ h1 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases modelF_two_torsion hn T₂ h2 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals solve
    | simp [χ₁, hnF, hneg]
    | (rw [hself]; simp [χ₁, hnF, hneg])
    | (rw [h0p]; simp [χ₁, hnF, hneg])
    | (rw [add_comm, h0p]; simp [χ₁, hnF, hneg])
    | (rw [h0m]; simp [χ₁, hnF, hneg])
    | (rw [add_comm, h0m]; simp [χ₁, hnF, hneg])
    | (rw [hpm]; simp [χ₁, hnF, hneg])
    | (rw [add_comm, hpm]; simp [χ₁, hnF, hneg])

lemma χ₂_add {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : n ≠ 0) {T₁ T₂ : (modelF F n).Point}
    (h1 : (2 : ℕ) • T₁ = 0) (h2 : (2 : ℕ) • T₂ = 0) : χ₂ n (T₁ + T₂) = χ₂ n T₁ * χ₂ n T₂ := by
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h2n : -(n : F) ≠ (n : F) := fun h => hnF (by linear_combination -h / 2)
  have h0 : (modelF F n).Nonsingular 0 0 := (modelF_ns hn 0 0).mpr (by ring)
  have hp : (modelF F n).Nonsingular (n : F) 0 := (modelF_ns hn (n : F) 0).mpr (by ring)
  have hm : (modelF F n).Nonsingular (-(n : F)) 0 := (modelF_ns hn (-(n : F)) 0).mpr (by ring)
  obtain ⟨h0p, h0m, hpm⟩ := two_torsion_add hn h0 hp hm
  have hself : ∀ {a : F} (h₁ h₂ : (modelF F n).Nonsingular a 0), Point.some a 0 h₁ + Point.some a 0 h₂ = 0 :=
    fun _ _ => Point.add_of_Y_eq rfl (by rw [modelF_negY, neg_zero])
  rcases modelF_two_torsion hn T₁ h1 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases modelF_two_torsion hn T₂ h2 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals solve
    | simp [χ₂, hnF, hnF.symm, h2n]
    | (rw [hself]; simp [χ₂, hnF.symm, h2n])
    | (rw [h0p]; simp [χ₂, hnF.symm, h2n])
    | (rw [add_comm, h0p]; simp [χ₂, hnF.symm, h2n])
    | (rw [h0m]; simp [χ₂, hnF.symm, h2n])
    | (rw [add_comm, h0m]; simp [χ₂, hnF.symm, h2n])
    | (rw [hpm]; simp [χ₂, hnF.symm, h2n])
    | (rw [add_comm, hpm]; simp [χ₂, hnF.symm, h2n])

lemma eq_of_χ_eq {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : n ≠ 0) {T₁ T₂ : (modelF F n).Point}
    (h1 : (2 : ℕ) • T₁ = 0) (h2 : (2 : ℕ) • T₂ = 0) (hc1 : χ₁ T₁ = χ₁ T₂) (hc2 : χ₂ n T₁ = χ₂ n T₂) :
    T₁ = T₂ := by
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hneg : -(n : F) ≠ 0 := neg_ne_zero.mpr hnF
  have h2n : -(n : F) ≠ (n : F) := fun h => hnF (by linear_combination -h / 2)
  rcases modelF_two_torsion hn T₁ h1 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases modelF_two_torsion hn T₂ h2 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals solve
    | rfl
    | (simp [χ₁, χ₂, hnF, hnF.symm, hneg, h2n] at hc1 hc2)

def r0 {F : Type*} [Field F] (n : ℕ) (x y : F) : F := (x ^ 2 + (n : F) ^ 2) / (2 * y)
def rn {F : Type*} [Field F] (n : ℕ) (x y : F) : F := (x ^ 2 - 2 * (n : F) * x - (n : F) ^ 2) / (2 * y)
def rmn {F : Type*} [Field F] (n : ℕ) (x y : F) : F := (x ^ 2 + 2 * (n : F) * x - (n : F) ^ 2) / (2 * y)

lemma r_identities {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : n ≠ 0)
    {xQ yQ xP yP : F} (hQ : (modelF F n).Nonsingular xQ yQ) (hP : (modelF F n).Nonsingular xP yP)
    (h2Q : (2 : ℕ) • (Point.some xQ yQ hQ : (modelF F n).Point) = Point.some xP yP hP) :
    r0 n xQ yQ ^ 2 = xP ∧ rn n xQ yQ ^ 2 = xP - (n : F) ∧ rmn n xQ yQ ^ 2 = xP + (n : F) ∧
    ∀ T : (modelF F n).Point, (2 : ℕ) • T = 0 →
      ∃ x' y' h', Point.some xQ yQ hQ + T = Point.some x' y' h' ∧
        r0 n x' y' = ((χ₁ T : ℤ) : F) * r0 n xQ yQ ∧
        rn n x' y' = ((χ₂ n T : ℤ) : F) * rn n xQ yQ ∧
        rmn n x' y' = (((χ₁ T * χ₂ n T : ℤˣ) : ℤ) : F) * rmn n xQ yQ := by
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hneg : -(n : F) ≠ 0 := neg_ne_zero.mpr hnF
  have h2n : -(n : F) ≠ (n : F) := fun h => hnF (by linear_combination -h / 2)
  have hyQ2 : yQ ^ 2 = xQ ^ 3 - (n : F) ^ 2 * xQ := (modelF_ns hn xQ yQ).mp hQ
  have hyQ_ne : yQ ≠ 0 := fun h0 => by
    rw [two_nsmul, Point.add_of_Y_eq rfl (by rw [h0, modelF_negY, neg_zero])] at h2Q; cases h2Q
  have h2yQ : 2 * yQ ≠ 0 := mul_ne_zero two_ne_zero hyQ_ne
  have hne : ¬(xQ = xQ ∧ yQ = (modelF F n).negY xQ yQ) := by
    rw [modelF_negY]; rintro ⟨_, h⟩; exact hyQ_ne (by linear_combination h / 2)
  have hxQ0 : xQ ≠ 0 := fun h0 => hyQ_ne (sq_eq_zero_iff.mp (by rw [hyQ2, h0]; ring))
  have hxQn : xQ ≠ (n : F) := fun h0 => hyQ_ne (sq_eq_zero_iff.mp (by rw [hyQ2, h0]; ring))
  have hxQmn : xQ ≠ -(n : F) := fun h0 => hyQ_ne (sq_eq_zero_iff.mp (by rw [hyQ2, h0]; ring))
  have hxP_eq : xP = (xQ ^ 2 + (n : F) ^ 2) ^ 2 / (2 * yQ) ^ 2 := by
    rw [two_nsmul, Point.add_some hne, Point.some.injEq] at h2Q
    rw [← h2Q.1, addX, slope_of_Y_ne rfl (fun h => hne ⟨rfl, h⟩), modelF_negY]
    simp only [modelF]
    rw [show yQ - -yQ = 2 * yQ by ring]
    field_simp [h2yQ]; linear_combination -8 * xQ * hyQ2
  have hr0 : r0 n xQ yQ ^ 2 = xP := by rw [hxP_eq, r0, div_pow]
  have hrn : rn n xQ yQ ^ 2 = xP - (n : F) := by
    rw [hxP_eq, rn]; field_simp [h2yQ]; linear_combination 4 * (n : F) * hyQ2
  have hrmn : rmn n xQ yQ ^ 2 = xP + (n : F) := by
    rw [hxP_eq, rmn]; field_simp [h2yQ]; linear_combination -4 * (n : F) * hyQ2
  refine ⟨hr0, hrn, hrmn, fun T hT => ?_⟩
  have haddT : ∀ {a : F} (ha : (modelF F n).Nonsingular a 0) (hxa : xQ ≠ a)
      (x' y' : F), x' = (yQ / (xQ - a)) ^ 2 - xQ - a → y' = -(yQ / (xQ - a)) * (x' - xQ) - yQ →
      ∃ h', Point.some xQ yQ hQ + Point.some a 0 ha = Point.some x' y' h' := fun {a} ha hxa x' y' hx' hy' => by
    have hne' : ¬(xQ = a ∧ yQ = (modelF F n).negY a 0) := fun h => hxa h.1
    have hsl : (modelF F n).slope xQ a yQ 0 = yQ / (xQ - a) := by rw [slope_of_X_ne hxa, sub_zero]
    have hX : (modelF F n).addX xQ a ((modelF F n).slope xQ a yQ 0) = x' := by
      rw [addX, hsl, hx']; simp [modelF]
    have hY : (modelF F n).addY xQ a yQ ((modelF F n).slope xQ a yQ 0) = y' := by
      rw [addY, negAddY, modelF_negY, hX, hsl, hy']; ring
    exact ⟨hX ▸ hY ▸ nonsingular_add hQ ha hne',
      by rw [Point.add_some hne', Point.some.injEq]; exact ⟨hX, hY⟩⟩
  rcases modelF_two_torsion hn T hT with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨xQ, yQ, hQ, by simp, by simp [χ₁], by simp [χ₂], by simp [χ₁, χ₂]⟩
  · obtain ⟨h', hEq⟩ := haddT h hxQ0 (-(n : F) ^ 2 / xQ) ((n : F) ^ 2 * yQ / xQ ^ 2)
      (by simp only [sub_zero]; field_simp [hxQ0]; linear_combination -hyQ2)
      (by simp only [sub_zero]; field_simp [hxQ0]; ring)
    refine ⟨_, _, h', hEq, ?_, ?_, ?_⟩ <;>
      (simp only [r0, rn, rmn, χ₁, χ₂, ↓reduceIte, hnF.symm, Units.val_mul, Units.val_one, Units.val_neg,
        Int.cast_mul, Int.cast_one, Int.cast_neg]; field_simp [h2yQ, hxQ0, hnF]; ring)
  · have hxn : xQ - (n : F) ≠ 0 := sub_ne_zero.mpr hxQn
    obtain ⟨h', hEq⟩ := haddT h hxQn ((n : F) * (xQ + (n : F)) / (xQ - (n : F)))
        (-2 * (n : F) ^ 2 * yQ / (xQ - (n : F)) ^ 2)
      (by field_simp [hxn]; linear_combination -hyQ2)
      (by field_simp [hxn]; ring)
    refine ⟨_, _, h', hEq, ?_, ?_, ?_⟩ <;>
      (simp only [r0, rn, rmn, χ₁, χ₂, ↓reduceIte, hnF, Units.val_mul, Units.val_one, Units.val_neg,
        Int.cast_mul, Int.cast_one, Int.cast_neg]; field_simp [h2yQ, hxn, hnF]; ring)
  · have hxmn : xQ + (n : F) ≠ 0 := fun h0 => hxQmn (eq_neg_of_add_eq_zero_left h0)
    have hxmns : xQ - -(n : F) = xQ + (n : F) := sub_neg_eq_add xQ (n : F)
    obtain ⟨h', hEq⟩ := haddT h hxQmn (-(n : F) * (xQ - (n : F)) / (xQ + (n : F)))
        (-2 * (n : F) ^ 2 * yQ / (xQ + (n : F)) ^ 2)
      (by rw [hxmns]; field_simp [hxmn]; linear_combination -hyQ2)
      (by rw [hxmns]; field_simp [hxmn]; ring)
    refine ⟨_, _, h', hEq, ?_, ?_, ?_⟩ <;>
      (simp only [r0, rn, rmn, χ₁, χ₂, ↓reduceIte, hneg, h2n, Units.val_mul, Units.val_one, Units.val_neg,
        Int.cast_mul, Int.cast_one, Int.cast_neg]; field_simp [h2yQ, hxmn, hnF]; ring)

end CongruentModel

/- Section 3: Continuous `H¹`, `quadratic_kummer`, and `LocalKummer` over `K` -/

section CohomologyAndKummer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma homology1_api (A : TopRep.{0} ℤ G) :
    (∀ x : continuousCohomology 1 A, ∃ z : cocycles A 1, (π A 1).hom z = x) ∧
    (∀ z : cocycles A 1, (π A 1).hom z = 0 ↔
      ∃ f : (homogeneousCochains A).X 0, ((homogeneousCochains A).toCycles 0 1).hom f = z) ∧
    Function.Injective ((homogeneousCochains A).iCycles 1).hom := by
  let K := homogeneousCochains A; let φ := K.toCycles 0 1
  let h₁ := K.homologyIsCokernel 0 1 (by simp); let h₂ := TopModuleCat.isColimitCoker φ
  let iso := IsColimit.coconePointUniqueUpToIso h₁ h₂
  have hπ : CategoryStruct.comp (K.homologyπ 1) iso.hom = TopModuleCat.cokerπ φ :=
    IsColimit.comp_coconePointUniqueUpToIso_hom h₁ h₂ WalkingParallelPair.one
  let isoK := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel 1 2 (by simp)) (TopModuleCat.isLimitKer (K.d 1 2))
  have hiK : CategoryStruct.comp isoK.hom (TopModuleCat.kerι (K.d 1 2)) = K.iCycles 1 :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  refine ⟨fun x => ?_, fun z => ?_, fun z₁ z₂ h => ?_⟩
  · obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective φ (iso.hom x)
    exact ⟨z, (bijective_of_isIso iso.hom).1 <| (congr_hom hπ z).trans hz⟩
  · refine ⟨fun h0 => (Submodule.Quotient.mk_eq_zero (LinearMap.range φ.hom.toLinearMap)).mp ?_,
      fun ⟨f, hf⟩ => hf ▸ congr_hom (K.toCycles_comp_homologyπ 0 1) f⟩
    change TopModuleCat.cokerπ φ z = 0
    rw [← congr_hom hπ, ConcreteCategory.comp_apply]; change iso.hom ((π A 1).hom z) = 0; rw [h0, map_zero]
  · apply (bijective_of_isIso isoK.hom).1; apply Subtype.ext
    have h1 := congr_hom hiK z₁; have h2 := congr_hom hiK z₂; simp only [ConcreteCategory.comp_apply] at h1 h2
    exact h1.trans (h.trans h2.symm)

lemma cocycle1_apply_mul (A : TopRep.{0} ℤ G) (z : cocycles A 1) (σ τ : G) :
    let c := ((homogeneousCochains A).iCycles 1).hom z
    c.1 1 (σ * τ) = c.1 1 σ + A.ρ σ (c.1 1 τ) := by
  intro c
  have hc : ((homogeneousCochains A).d 1 2).hom c = 0 := by
    have := congr_hom ((homogeneousCochains A).iCycles_d 1 2) z; simp only [ConcreteCategory.comp_apply] at this; exact this
  have hd : ((d A 2).hom c.1) 1 σ (σ * τ) = 0 := by
    have h0 := congrArg Subtype.val hc; rw [homogeneousCochains.d_apply] at h0
    exact DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (DFunLike.ext_iff.1 h0 1) σ) (σ * τ)
  simp only [d_succ, d_zero, hom_sub, hom_ofHom, ContIntertwiningMap.sub_apply,
    coind₁ι_toFun, coind₁Map_toFun, ContinuousMap.const_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, ContinuousMap.sub_apply] at hd
  have hinv : A.ρ σ (c.1 1 τ) = c.1 σ (σ * τ) := by
    simpa [mul_inv_cancel_left] using DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c.2 σ) σ) (σ * τ)
  rw [hinv]; exact eq_add_of_sub_eq' (sub_eq_zero.mp hd).symm

lemma coboundary1_apply (A : TopRep.{0} ℤ G) (f : (homogeneousCochains A).X 0) (σ : G) :
    (((homogeneousCochains A).iCycles 1).hom (((homogeneousCochains A).toCycles 0 1).hom f)).1 1 σ =
      A.ρ σ (f.1 1) - f.1 1 := by
  have hd := congr_hom ((homogeneousCochains A).toCycles_i 0 1) f; simp only [ConcreteCategory.comp_apply] at hd
  rw [hd, homogeneousCochains.d_apply]
  have hinv : A.ρ σ (f.1 1) = f.1 σ := by simpa [inv_mul_cancel] using DFunLike.ext_iff.1 (f.2 σ) σ
  rw [hinv]; simp [d_succ, d_zero, hom_sub, ContIntertwiningMap.sub_apply, coind₁ι_toFun, coind₁Map_toFun]

lemma cont_orbit {K : Type} [Field K] (E : Affine K) (Q : E.galoisRepresentation) :
    Continuous (fun σ : Gal K => E.galoisRepresentation.ρ σ Q) := by
  let X := E.galoisRepresentation
  let : DiscreteTopology X := ⟨X.hV3.ext_iff.mpr fun _ => Iff.rfl⟩
  rw [continuous_discrete_rng]; intro R; rw [isOpen_iff_mem_nhds]; intro σ hσ
  cases Q with
  | zero =>
    filter_upwards with τ
    have h0 (g : Gal K) : X.ρ g (0 : X) = 0 := map_zero _
    change X.ρ τ (0 : X) ∈ ({R} : Set _); rw [h0 τ]; exact h0 σ ▸ hσ
  | some x y h =>
    let F : IntermediateField K (AC K) := adjoin K ({x, y} : Set _)
    have : FiniteDimensional K F := finiteDimensional_adjoin fun z _ => ((isAlgebraic K).isAlgebraic z).isIntegral
    let σ' : Gal(AC K/K) := σ
    refine Filter.mem_of_superset (((fixingSubgroup_isOpen F).leftCoset σ').mem_nhds
      ⟨1, F.fixingSubgroup.one_mem, mul_one σ'⟩) ?_
    rintro τ ⟨g, hg, rfl⟩; let g' : Gal K := g
    have hgx : g x = x := hg ⟨x, subset_adjoin _ _ (Set.mem_insert _ _)⟩
    have hgy : g y = y := hg ⟨y, subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)⟩
    have hs : X.ρ g' (Point.some x y h) = Point.some x y h := by change Point.some (g x) (g y) _ = _; congr 1
    change X.ρ (σ * g') (Point.some x y h) ∈ ({R} : Set _)
    rw [map_mul]; change X.ρ σ (X.ρ g' (Point.some x y h)) ∈ ({R} : Set _); rw [hs]; exact hσ

lemma fixed_by_galois_mem_base (F : Type) [Field F] [CharZero F] (x : AC F)
    (hx : ∀ τ : AC F ≃ₐ[F] AC F, τ x = x) : ∃ a : F, algebraMap F (AC F) a = x := by
  let L : IntermediateField F (AC F) := adjoin F ({x} : Set _)
  have : FiniteDimensional F L := finiteDimensional_adjoin fun z _ => (isAlgebraic F).isIntegral.isIntegral z
  let M := normalClosure F L (AC F); have : FiniteDimensional F M := normalClosure.is_finiteDimensional F L (AC F)
  have : IsAlgClosure F (AC F) := ⟨isAlgClosed F, isAlgebraic F⟩
  have : Normal F (AC F) := IsAlgClosure.normal F (AC F); have : Normal F M := normalClosure.normal F L (AC F)
  have : IsGalois F M := {}
  have hxM : x ∈ M := le_normalClosure L (subset_adjoin F _ (by simp))
  have hfix : (⟨x, hxM⟩ : M) ∈ fixedField (⊤ : Subgroup (M ≃ₐ[F] M)) := fun ⟨σ, _⟩ => Subtype.ext <| by
    change (σ ⟨x, hxM⟩ : AC F) = x
    rw [← show (σ.liftNormal (AC F)) x = (σ ⟨x, hxM⟩ : AC F) from σ.liftNormal_commutes (AC F) ⟨x, hxM⟩]; exact hx _
  rw [IsGalois.fixedField_top, mem_bot] at hfix
  obtain ⟨a, ha⟩ := hfix; exact ⟨a, congrArg (fun y : M => (y : AC F)) ha⟩

lemma quadratic_kummer (K : Type) [Field K] [CharZero K]
    (ψ : Gal(AC K/K) →* ℤˣ) (hψ_open : IsOpen {τ : Gal(AC K/K) | ψ τ = 1}) :
    ∃ (α : Kˣ) (s : (AC K)ˣ), (s : AC K) ^ 2 = algebraMap K (AC K) (α : K) ∧
      ∀ τ : Gal(AC K/K), τ (s : AC K) = ((ψ τ : ℤ) : AC K) * (s : AC K) := by
  have : IsAlgClosure K (AC K) := ⟨isAlgClosed K, isAlgebraic K⟩
  have : Normal K (AC K) := IsAlgClosure.normal K (AC K)
  obtain ⟨M, _, _, hMsub⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (AC K) _).mp (hψ_open.mem_nhds (by simp))
  have : IsGalois K M := {}
  let G := M ≃ₐ[K] M
  let resM : Gal(AC K/K) →* G := AlgEquiv.restrictNormalHom M
  have hresM : ∀ (τ : Gal(AC K/K)) (x : M), (resM τ x : AC K) = τ (x : AC K) := fun τ x =>
    AlgEquiv.restrictNormal_commutes τ M x
  have hsurj : Function.Surjective resM := fun σ =>
    ⟨σ.liftNormal (AC K), AlgEquiv.ext fun x => Subtype.ext <| (hresM _ x).trans (σ.liftNormal_commutes (AC K) x)⟩
  let liftM := fun σ => choose (hsurj σ); have hliftM : ∀ σ, resM (liftM σ) = σ := fun σ => choose_spec (hsurj σ)
  let ψbar : G → ℤˣ := fun σ => ψ (liftM σ)
  have hψbar : ∀ τ : Gal(AC K/K), ψ τ = ψbar (resM τ) := fun τ => by
    have h1 : ψ (τ⁻¹ * liftM (resM τ)) = 1 := hMsub fun x => by
      change τ⁻¹ ((liftM (resM τ)) x.1) = x.1; rw [← hresM, hliftM, hresM]; exact τ.symm_apply_apply x.1
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  have hψbar_one : ψbar 1 = 1 := by have := hψbar 1; rw [map_one, map_one] at this; exact this.symm
  have hψbar_mul : ∀ σ₁ σ₂ : G, ψbar (σ₁ * σ₂) = ψbar σ₁ * ψbar σ₂ := fun σ₁ σ₂ => by
    have h := hψbar (liftM σ₁ * liftM σ₂); rw [map_mul, map_mul, hliftM, hliftM] at h; exact h.symm
  let c : G → M := fun σ => ((ψbar σ : ℤ) : M)
  have hlin : LinearIndependent M (fun σ : G => (σ.toAlgHom.toLinearMap : M →ₗ[K] M)) :=
    (linearIndependent_algHom_toLinearMap K M M).comp _ AlgEquiv.coe_toAlgHom_injective
  have hne : (∑ σ : G, c σ • (σ.toAlgHom.toLinearMap : M →ₗ[K] M)) ≠ 0 := fun h0 => by
    have h1 := linearIndependent_iff'.mp hlin Finset.univ c h0 1 (Finset.mem_univ 1)
    dsimp [c] at h1; rw [hψbar_one] at h1; simp at h1
  obtain ⟨a, ha⟩ : ∃ a : M, (∑ σ : G, c σ * σ a) ≠ 0 := by
    by_contra! hall; exact hne (LinearMap.ext fun a => by simpa [LinearMap.sum_apply] using hall a)
  let s₀ : M := ∑ σ : G, c σ * σ a
  have hs₀_act : ∀ ρ : G, ρ s₀ = c ρ * s₀ := fun ρ => by
    have h1 : ρ s₀ = ∑ σ : G, c σ * (ρ * σ) a := by simp only [s₀, c, map_sum, map_mul, map_intCast]; rfl
    rw [h1, Fintype.sum_equiv (Equiv.mulLeft ρ) _ (fun σ => c (ρ⁻¹ * σ) * σ a) (fun σ => by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hinv : ψbar ρ⁻¹ = ψbar ρ := mul_right_cancel <| by rw [← hψbar_mul, inv_mul_cancel, hψbar_one, Int.units_mul_self]
    dsimp [c]; rw [hψbar_mul, hinv]; push_cast; ring
  have hs₀_sq : s₀ ^ 2 ∈ fixedField (⊤ : Subgroup G) := fun ⟨ρ, _⟩ => by
    change ρ (s₀ ^ 2) = s₀ ^ 2; rw [map_pow, hs₀_act ρ, mul_pow]
    have hsq : c ρ ^ 2 = 1 := by dsimp [c]; exact_mod_cast (show ((ψbar ρ : ℤ)) ^ 2 = 1 by rw [← val_pow_eq_pow_val, Int.units_sq]; rfl)
    rw [hsq, one_mul]
  rw [IsGalois.fixedField_top, mem_bot] at hs₀_sq
  obtain ⟨α₀, hα₀⟩ := hs₀_sq
  refine ⟨Units.mk0 α₀ fun h0 => ha (sq_eq_zero_iff.mp (by rw [h0, map_zero] at hα₀; exact hα₀.symm)),
    Units.mk0 (s₀ : AC K) (by exact_mod_cast ha), (congrArg (fun x : M => (x : AC K)) hα₀).symm, fun τ => ?_⟩
  change τ (s₀ : AC K) = ((ψ τ : ℤ) : AC K) * (s₀ : AC K)
  rw [← hresM τ s₀, hs₀_act (resM τ)]; dsimp [c]; rw [hψbar τ]

def LocalKummer (L : Type*) [Field L] (N D₁ D₂ : L) : Prop :=
  (IsSquare D₁ ∧ IsSquare D₂) ∨
  (IsSquare (-D₁) ∧ IsSquare (-N * D₂)) ∨
  (IsSquare (N * D₁) ∧ IsSquare (2 * D₂)) ∨
  (IsSquare (-N * D₁) ∧ IsSquare (-2 * N * D₂)) ∨
  (∃ x y : L, y ^ 2 = x * (x - N) * (x + N) ∧ y ≠ 0 ∧
    IsSquare (D₁ * x) ∧ IsSquare (D₂ * (x - N)) ∧ IsSquare (D₁ * D₂ * (x + N)))

noncomputable def eqPointEquiv {F : Type*} [Field F] {W₁ W₂ : Affine F} (h : W₁ = W₂) :
    W₁.Point ≃+ W₂.Point := h ▸ AddEquiv.refl W₁.Point

lemma eqPointEquiv_some {F : Type*} [Field F] {W₁ W₂ : Affine F} (h : W₁ = W₂)
    (x y : F) (hx : W₁.Nonsingular x y) :
    eqPointEquiv h (Point.some x y hx) = Point.some x y (h ▸ hx) := by subst h; rfl

lemma eqPointEquiv_symm_some {F : Type*} [Field F] {W₁ W₂ : Affine F} (h : W₁ = W₂)
    (x y : F) (hx : W₂.Nonsingular x y) :
    (eqPointEquiv h).symm (Point.some x y hx) = Point.some x y (h.symm ▸ hx) := by subst h; rfl

lemma χ₁_eqPointEquiv {F : Type*} [Field F] {W₁ W₂ : Affine F} (h : W₁ = W₂) (P : W₁.Point) :
    χ₁ (eqPointEquiv h P) = χ₁ P := by subst h; rfl

lemma χ₂_eqPointEquiv {F : Type*} [Field F] {W₁ W₂ : Affine F} (h : W₁ = W₂) (n : ℕ) (P : W₁.Point) :
    χ₂ n (eqPointEquiv h P) = χ₂ n P := by subst h; rfl

lemma local_kummer_class {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L)
    {n : ℕ} (hn : n ≠ 0) (z : Gal K → (modelF K n).galoisRepresentation)
    (hz2 : ∀ σ, (2 : ℕ) • z σ = 0)
    (d₁ d₂ : Kˣ) (s₁ s₂ : (AC K)ˣ)
    (hs₁_sq : (s₁ : AC K) ^ 2 = algebraMap K (AC K) (d₁ : K))
    (hs₂_sq : (s₂ : AC K) ^ 2 = algebraMap K (AC K) (d₂ : K))
    (hs₁_act : ∀ σ : Gal K, σ.toAlgHom (s₁ : AC K) = ((χ₁ (z σ) : ℤ) : AC K) * (s₁ : AC K))
    (hs₂_act : ∀ σ : Gal K, σ.toAlgHom (s₂ : AC K) = ((χ₂ n (z σ) : ℤ) : AC K) * (s₂ : AC K))
    (Q : (modelF K n).galoisRepresentation)
    (hloc : ∀ τ : Gal L, z (gMap f τ) =
      (modelF K n).galoisRepresentation.ρ (gMap f τ) Q - Q) :
    LocalKummer L (n : L) (f (d₁ : K)) (f (d₂ : K)) := by
  have : IsAlgClosure K (AC K) := ⟨isAlgClosed K, isAlgebraic K⟩
  have : Normal K (AC K) := IsAlgClosure.normal K (AC K)
  let φ := gMap f
  let _ : Algebra K L := f.toAlgebra
  let ι : AC K →ₐ[K] AC L := IsAlgClosed.lift (R := K) (S := AC K) (M := AC L)
  let _ : Algebra (AC K) (AC L) := ι.toRingHom.toAlgebra
  have : IsScalarTower K (AC K) (AC L) := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have hι_comm : ∀ (τ : Gal L) (a : AC K), τ.toAlgHom (ι a) = ι ((φ τ).toAlgHom a) := fun τ a =>
    (AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (AC K) a).symm
  have hE_K : (modelF K n)⁄(AC K) = modelF (AC K) n := by ext <;> simp [modelF]
  let eqP : (modelF K n).galoisRepresentation ≃+ (modelF (AC K) n).Point := eqPointEquiv hE_K
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set D₁ : L := f (d₁ : K)
  set D₂ : L := f (d₂ : K)
  have hD₁_ne : D₁ ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ f.injective (mem_nonZeroDivisors_of_ne_zero d₁.ne_zero)
  have hD₂_ne : D₂ ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors _ f.injective (mem_nonZeroDivisors_of_ne_zero d₂.ne_zero)
  have hfixL : ∀ a : AC K, (∀ τ : Gal L, (φ τ).toAlgHom a = a) →
      ∃ b : L, algebraMap L (AC L) b = ι a := fun a ha =>
    fixed_by_galois_mem_base L (ι a) fun τ => by
      have := hι_comm (τ : Gal L) a; rw [ha (τ : Gal L)] at this; exact this
  have hρ_some : ∀ (σ : Gal K) (x y : AC K) (h : (modelF (AC K) n).Nonsingular x y),
      eqP ((modelF K n).galoisRepresentation.ρ σ (eqP.symm (Point.some x y h))) =
        Point.some (σ.toAlgHom x) (σ.toAlgHom y)
          ((modelF_ns hn _ _).mpr (by
            have := (modelF_ns hn x y).mp h
            simpa [map_pow, map_sub, map_mul] using congrArg σ.toAlgHom this)) := fun σ x y h => by
    change eqPointEquiv hE_K (Point.map σ.toAlgHom ((eqPointEquiv hE_K).symm (Point.some x y h))) = _
    rw [eqPointEquiv_symm_some hE_K x y h, Point.map_some, eqPointEquiv_some hE_K]
  let Q0 : (modelF (AC K) n).Point := eqP Q
  let z0 : Gal K → (modelF (AC K) n).Point := fun σ => eqP (z σ)
  have hχ₁_eq : ∀ σ, χ₁ (z σ) = χ₁ (z0 σ) := fun σ => (χ₁_eqPointEquiv hE_K (z σ)).symm
  have hχ₂_eq : ∀ σ, χ₂ n (z σ) = χ₂ n (z0 σ) := fun σ => (χ₂_eqPointEquiv hE_K n (z σ)).symm
  have hz0_2 : ∀ σ, (2 : ℕ) • z0 σ = 0 := fun σ =>
    (map_nsmul eqP 2 (z σ)).symm.trans (by rw [hz2 σ]; exact map_zero eqP)
  have hloc0 : ∀ τ : Gal L, eqP ((modelF K n).galoisRepresentation.ρ (φ τ) Q) = Q0 + z0 (φ τ) := fun τ => by
    have h := congrArg eqP (hloc τ)
    rw [map_sub eqP] at h
    exact eq_add_of_sub_eq' h.symm
  have htriv : (∀ τ : Gal L, z0 (φ τ) = 0) → IsSquare D₁ ∧ IsSquare D₂ := fun hz0 => by
    obtain ⟨u₁, hu₁⟩ := hfixL s₁ fun τ => by
      have h := hs₁_act (φ τ); rw [hχ₁_eq, hz0 τ] at h; simpa [χ₁] using h
    obtain ⟨u₂, hu₂⟩ := hfixL s₂ fun τ => by
      have h := hs₂_act (φ τ); rw [hχ₂_eq, hz0 τ] at h; simpa [χ₂] using h
    refine ⟨⟨u₁, (algebraMap L (AC L)).injective ?_⟩, ⟨u₂, (algebraMap L (AC L)).injective ?_⟩⟩
    · rw [map_mul, hu₁, ← sq, ← map_pow, hs₁_sq]
      exact (IsScalarTower.algebraMap_apply K L (AC L) _).symm.trans
        (IsScalarTower.algebraMap_apply K (AC K) (AC L) _)
    · rw [map_mul, hu₂, ← sq, ← map_pow, hs₂_sq]
      exact (IsScalarTower.algebraMap_apply K L (AC L) _).symm.trans
        (IsScalarTower.algebraMap_apply K (AC K) (AC L) _)
  cases hQ0 : Q0 with
  | zero =>
    refine Or.inl (htriv fun τ => ?_)
    have h := hloc0 τ
    rw [hQ0] at h
    change eqP ((modelF K n).galoisRepresentation.ρ (φ τ) Q) = 0 + z0 (φ τ) at h
    rw [zero_add] at h
    have h0 : Q = 0 := eqP.injective (hQ0.trans (map_zero eqP).symm)
    rw [h0] at h
    have hρ0 : (modelF K n).galoisRepresentation.ρ (φ τ) 0 = 0 := map_zero _
    rw [hρ0, map_zero eqP] at h; exact h.symm
  | some xQ yQ hQ =>
    have hQeq : Q = eqP.symm (Point.some xQ yQ hQ) := eqP.injective (hQ0.trans (eqP.apply_symm_apply _).symm)
    cases hP0 : (2 : ℕ) • (Point.some xQ yQ hQ : (modelF (AC K) n).Point) with
    | zero =>
      refine Or.inl (htriv fun τ => ?_)
      have h := hloc0 τ; rw [hQeq, hρ_some (φ τ) xQ yQ hQ, hQ0] at h
      have hfixQ : Point.some ((φ τ).toAlgHom xQ) ((φ τ).toAlgHom yQ)
          ((modelF_ns hn _ _).mpr (by
            have := (modelF_ns hn xQ yQ).mp hQ
            simpa [map_pow, map_sub, map_mul] using congrArg (φ τ).toAlgHom this)) = Point.some xQ yQ hQ := by
        rcases modelF_two_torsion hn _ hP0 with h0 | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩
        · cases h0
        · obtain ⟨rfl, rfl⟩ := (Point.some.injEq _ _ _ _ _ _).mp h0
          exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨map_zero _, map_zero _⟩
        · obtain ⟨rfl, rfl⟩ := (Point.some.injEq _ _ _ _ _ _).mp h0
          exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨map_natCast _ _, map_zero _⟩
        · obtain ⟨rfl, rfl⟩ := (Point.some.injEq _ _ _ _ _ _).mp h0
          exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨by simp, map_zero _⟩
      rw [hfixQ] at h; exact left_eq_add.mp h
    | some xP yP hP =>
      obtain ⟨hr0, hrn, hrmn, haddT⟩ := r_identities hn hQ hP hP0
      have hτ_Q : ∀ τ : Gal L, ∃ x' y' h',
          Point.some ((φ τ).toAlgHom xQ) ((φ τ).toAlgHom yQ)
            ((modelF_ns hn _ _).mpr (by
              have := (modelF_ns hn xQ yQ).mp hQ
              simpa [map_pow, map_sub, map_mul] using congrArg (φ τ).toAlgHom this)) = Point.some x' y' h' ∧
          r0 n x' y' = ((χ₁ (z0 (φ τ)) : ℤ) : AC K) * r0 n xQ yQ ∧
          rn n x' y' = ((χ₂ n (z0 (φ τ)) : ℤ) : AC K) * rn n xQ yQ ∧
          rmn n x' y' = (((χ₁ (z0 (φ τ)) * χ₂ n (z0 (φ τ)) : ℤˣ) : ℤ) : AC K) * rmn n xQ yQ := fun τ => by
        obtain ⟨x', y', h', heq, h1, h2, h3⟩ := haddT (z0 (φ τ)) (hz0_2 (φ τ))
        have h := hloc0 τ; rw [hQeq, hρ_some (φ τ) xQ yQ hQ, hQ0] at h
        exact ⟨x', y', h', h.trans heq, h1, h2, h3⟩
      have hτ_r : ∀ τ : Gal L,
          (φ τ).toAlgHom (r0 n xQ yQ) = ((χ₁ (z0 (φ τ)) : ℤ) : AC K) * r0 n xQ yQ ∧
          (φ τ).toAlgHom (rn n xQ yQ) = ((χ₂ n (z0 (φ τ)) : ℤ) : AC K) * rn n xQ yQ ∧
          (φ τ).toAlgHom (rmn n xQ yQ) = (((χ₁ (z0 (φ τ)) * χ₂ n (z0 (φ τ)) : ℤˣ) : ℤ) : AC K) * rmn n xQ yQ := fun τ => by
        obtain ⟨x', y', _, hpt, h1, h2, h3⟩ := hτ_Q τ
        obtain ⟨hx', hy'⟩ := (Point.some.injEq _ _ _ _ _ _).mp hpt
        refine ⟨?_, ?_, ?_⟩
        · rw [← h1, ← hx', ← hy']; simp [r0, map_div₀, map_add, map_pow, map_mul, map_natCast, map_ofNat]
        · rw [← h2, ← hx', ← hy']; simp [rn, map_div₀, map_sub, map_pow, map_mul, map_natCast, map_ofNat]
        · rw [← h3, ← hx', ← hy']; simp [rmn, map_div₀, map_sub, map_add, map_pow, map_mul, map_natCast, map_ofNat]
      have hxP_fix : ∀ τ : Gal L, (φ τ).toAlgHom xP = xP := fun τ => by
        rw [← hr0, map_pow, (hτ_r τ).1, mul_pow]
        have hsq : (((χ₁ (z0 (φ τ)) : ℤ) : AC K)) ^ 2 = 1 := by
          exact_mod_cast (show ((χ₁ (z0 (φ τ)) : ℤ)) ^ 2 = 1 by rw [← val_pow_eq_pow_val, Int.units_sq]; rfl)
        rw [hsq, one_mul]
      have hyP_fix : ∀ τ : Gal L, (φ τ).toAlgHom yP = yP := fun τ => by
        have h2Q : (2 : ℕ) • Q = eqP.symm (Point.some xP yP hP) := eqP.injective <| by
          rw [map_nsmul eqP, eqP.apply_symm_apply]; exact (congrArg ((2 : ℕ) • ·) hQ0).trans hP0
        have h2' : eqP ((modelF K n).galoisRepresentation.ρ (φ τ) ((2 : ℕ) • Q)) = Point.some xP yP hP := by
          rw [map_nsmul ((modelF K n).galoisRepresentation.ρ (φ τ)), map_nsmul eqP, hloc0 τ,
            nsmul_add, hz0_2 (φ τ), add_zero, hQ0, hP0]
        rw [h2Q, hρ_some (φ τ) xP yP hP] at h2'
        exact ((Point.some.injEq _ _ _ _ _ _).mp h2').2
      obtain ⟨xL, hxL⟩ := hfixL xP hxP_fix
      obtain ⟨yL, hyL⟩ := hfixL yP hyP_fix
      have hyeq : yL ^ 2 = xL * (xL - (n : L)) * (xL + (n : L)) := (algebraMap L (AC L)).injective <| by
        have h := (modelF_ns hn xP yP).mp hP
        have h' : ι (yP ^ 2) = ι (xP * (xP - (n : AC K)) * (xP + (n : AC K))) := congrArg ι (by linear_combination h)
        simpa only [map_pow, map_mul, map_sub, map_add, map_natCast, hxL, hyL] using h'
      have hsq1 : IsSquare (D₁ * xL) := by
        obtain ⟨u, hu⟩ := hfixL (s₁ * r0 n xQ yQ) fun τ => by
          rw [map_mul, hs₁_act (φ τ), hχ₁_eq, (hτ_r τ).1]
          have h1 : (((χ₁ (z0 (φ τ)) : ℤ) : AC K)) ^ 2 = 1 := by
            exact_mod_cast (show ((χ₁ (z0 (φ τ)) : ℤ)) ^ 2 = 1 by rw [← val_pow_eq_pow_val, Int.units_sq]; rfl)
          linear_combination (s₁ : AC K) * r0 n xQ yQ * h1
        refine ⟨u, (algebraMap L (AC L)).injective ?_⟩
        rw [map_mul, map_mul, hu, hxL, ← sq, ← map_pow, mul_pow, hs₁_sq, hr0, map_mul]
        congr 1; exact (IsScalarTower.algebraMap_apply K L (AC L) _).symm.trans (IsScalarTower.algebraMap_apply K (AC K) (AC L) _)
      have hsq2 : IsSquare (D₂ * (xL - (n : L))) := by
        obtain ⟨u, hu⟩ := hfixL (s₂ * rn n xQ yQ) fun τ => by
          rw [map_mul, hs₂_act (φ τ), hχ₂_eq, (hτ_r τ).2.1]
          have h1 : (((χ₂ n (z0 (φ τ)) : ℤ) : AC K)) ^ 2 = 1 := by
            exact_mod_cast (show ((χ₂ n (z0 (φ τ)) : ℤ)) ^ 2 = 1 by rw [← val_pow_eq_pow_val, Int.units_sq]; rfl)
          linear_combination (s₂ : AC K) * rn n xQ yQ * h1
        refine ⟨u, (algebraMap L (AC L)).injective ?_⟩
        rw [map_mul, map_mul, map_sub, map_natCast, hu, hxL, ← sq, ← map_pow, mul_pow, hs₂_sq, hrn, map_mul, map_sub, map_natCast]
        congr 1; exact (IsScalarTower.algebraMap_apply K L (AC L) _).symm.trans (IsScalarTower.algebraMap_apply K (AC K) (AC L) _)
      have hsq3 : IsSquare (D₁ * D₂ * (xL + (n : L))) := by
        obtain ⟨u, hu⟩ := hfixL ((s₁ : AC K) * s₂ * rmn n xQ yQ) fun τ => by
          rw [map_mul, map_mul, hs₁_act (φ τ), hs₂_act (φ τ), hχ₁_eq, hχ₂_eq, (hτ_r τ).2.2]
          have h1 : (((χ₁ (z0 (φ τ)) : ℤ) : AC K)) ^ 2 = 1 := by
            exact_mod_cast (show ((χ₁ (z0 (φ τ)) : ℤ)) ^ 2 = 1 by rw [← val_pow_eq_pow_val, Int.units_sq]; rfl)
          have h2 : (((χ₂ n (z0 (φ τ)) : ℤ) : AC K)) ^ 2 = 1 := by
            exact_mod_cast (show ((χ₂ n (z0 (φ τ)) : ℤ)) ^ 2 = 1 by rw [← val_pow_eq_pow_val, Int.units_sq]; rfl)
          simp only [Units.val_mul, Int.cast_mul]
          linear_combination (s₁ : AC K) * s₂ * rmn n xQ yQ * (((χ₂ n (z0 (φ τ)) : ℤ) : AC K) ^ 2 * h1 + h2)
        refine ⟨u, (algebraMap L (AC L)).injective ?_⟩
        rw [map_mul, map_mul, map_mul, map_add, map_natCast, hu, hxL, ← sq, ← map_pow, mul_pow, mul_pow,
          hs₁_sq, hs₂_sq, hrmn, map_mul, map_mul, map_add, map_natCast]
        congr 1; congr 1
        · exact (IsScalarTower.algebraMap_apply K L (AC L) _).symm.trans (IsScalarTower.algebraMap_apply K (AC K) (AC L) _)
        · exact (IsScalarTower.algebraMap_apply K L (AC L) _).symm.trans (IsScalarTower.algebraMap_apply K (AC K) (AC L) _)
      by_cases hy0 : yL = 0
      · rw [hy0, zero_pow two_ne_zero] at hyeq
        rcases mul_eq_zero.mp hyeq.symm with h12 | h3
        · rcases mul_eq_zero.mp h12 with rfl | h2
          · refine Or.inr (Or.inl ⟨?_, by convert hsq2 using 1; ring⟩)
            obtain ⟨u₂, hu₂⟩ := hsq2; obtain ⟨u₃, hu₃⟩ := hsq3
            have hu₂_ne : u₂ ≠ 0 := fun h0 => by
              rw [h0, mul_zero, zero_sub, mul_neg] at hu₂
              exact mul_ne_zero hD₂_ne hnL (neg_eq_zero.mp hu₂)
            refine ⟨u₃ / u₂, ?_⟩
            field_simp [hu₂_ne]
            have h2' : u₂ ^ 2 = -(D₂ * (n : L)) := by rw [sq, ← hu₂]; ring
            have h3' : u₃ ^ 2 = D₁ * D₂ * (n : L) := by rw [sq, ← hu₃]; ring
            linear_combination -h3' - D₁ * h2'
          · have hxL_eq : xL = (n : L) := sub_eq_zero.mp h2
            subst hxL_eq
            refine Or.inr (Or.inr (Or.inl ⟨by convert hsq1 using 1; ring, ?_⟩))
            obtain ⟨u₁, hu₁⟩ := hsq1; obtain ⟨u₃, hu₃⟩ := hsq3
            have hu₁_ne : u₁ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hu₁; exact mul_ne_zero hD₁_ne hnL hu₁
            refine ⟨u₃ / u₁, ?_⟩
            field_simp [hu₁_ne]
            have h1' : u₁ ^ 2 = D₁ * (n : L) := by rw [sq, ← hu₁]
            have h3' : u₃ ^ 2 = 2 * D₁ * D₂ * (n : L) := by rw [sq, ← hu₃]; ring
            linear_combination -h3' + 2 * D₂ * h1'
        · have hxL_eq : xL = -(n : L) := eq_neg_of_add_eq_zero_left h3
          subst hxL_eq
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by convert hsq1 using 1; ring,
            by convert hsq2 using 1; ring⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨xL, yL, hyeq, hy0, hsq1, hsq2, hsq3⟩)))

end CohomologyAndKummer

/- Section 4: Places, valuations, and residue maps of K ≃ₐ[ℚ] ℚ -/

section PlacesOfK

open NumberField IsDedekindDomain

lemma algEquiv_ratCast {K : Type*} [Field K] [CharZero K] (e : K ≃ₐ[ℚ] ℚ) (q : ℚ) :
    e (q : K) = q := map_ratCast e q

lemma eq_ratCast_of_algEquiv {K : Type*} [Field K] [CharZero K] (e : K ≃ₐ[ℚ] ℚ) (k : K) :
    k = (e k : K) := e.injective (by rw [algEquiv_ratCast])

noncomputable def eO {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ) : ℤ ≃+* 𝓞 K :=
  RingEquiv.ofBijective (Int.castRingHom (𝓞 K))
    ⟨Int.cast_injective, fun a => by
      have hint : IsIntegral ℤ (e (a : K)) := a.2.map e.toRingHom.toIntAlgHom
      obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      refine ⟨m, Subtype.ext ?_⟩
      change (m : K) = (a : K)
      rw [eq_ratCast_of_algEquiv e (a : K), ← show (m : ℚ) = e (a : K) from hm, Rat.cast_intCast]⟩

lemma eO_apply {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ) (m : ℤ) :
    eO e m = (m : 𝓞 K) := rfl

noncomputable def vInf {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ) : InfinitePlace K :=
  InfinitePlace.mk ((Complex.ofRealHom.comp (Rat.castHom ℝ)).comp e.toRingHom)

lemma vInf_isReal {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ) : (vInf e).IsReal := by
  rw [InfinitePlace.isReal_iff]
  ext k
  have hk : k = (e k : K) := eq_ratCast_of_algEquiv e k
  rw [hk, map_ratCast, map_ratCast]

lemma embInf_algebraMap {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ) (k : K) :
    InfinitePlace.Completion.extensionEmbeddingOfIsReal (vInf_isReal e)
      (algebraMap K (vInf e).Completion k) = (e k : ℝ) := by
  conv_lhs => rw [eq_ratCast_of_algEquiv e k]
  rw [map_ratCast, map_ratCast]

noncomputable def vFin {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 K) where
  asIdeal := Ideal.span {(p : 𝓞 K)}
  isPrime := by
    have hne : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [Ideal.span_singleton_prime hne]
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpe : Prime (eO e (p : ℤ)) := (MulEquiv.prime_iff (eO e).toMulEquiv).mpr hpZ
    simpa [eO_apply] using hpe
  ne_bot := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)

lemma mem_vFin_iff {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (p : ℕ) (hp : p.Prime) (m : ℤ) :
    (m : 𝓞 K) ∈ (vFin e p hp).asIdeal ↔ (p : ℤ) ∣ m := by
  change (m : 𝓞 K) ∈ Ideal.span {(p : 𝓞 K)} ↔ _
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨(eO e).symm r, (eO e).injective ?_⟩
    rw [map_mul, eO_apply, eO_apply, RingEquiv.apply_symm_apply]; simpa using hr
  · rintro ⟨k, rfl⟩
    exact ⟨(k : 𝓞 K), by push_cast; rfl⟩

lemma vFin_intVal_prime {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (p : ℕ) (hp : p.Prime) :
    (vFin e p hp).intValuation (p : 𝓞 K) = WithZero.exp (-1 : ℤ) := by
  let v := vFin e p hp
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [v.intValuation_if_neg hp0]
  have hsp : Ideal.span {(p : 𝓞 K)} = v.asIdeal := rfl
  rw [hsp]
  have hirr : Irreducible (Associates.mk v.asIdeal) :=
    Associates.irreducible_mk.mpr v.irreducible
  rw [Associates.count_self hirr]
  rfl

lemma vFin_intVal_nat {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (p : ℕ) (hp : p.Prime) {m : ℕ} (hm : m ≠ 0) :
    (vFin e p hp).intValuation (m : 𝓞 K) = WithZero.exp (-(padicValNat p m : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  let v := vFin e p hp
  set k := m.factorization p
  set u := m / p ^ k
  have hmul : p ^ k * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hndvd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hm
  have hnotmem : (u : 𝓞 K) ∉ v.asIdeal := by
    rw [← Int.cast_natCast u, mem_vFin_iff e p hp (u : ℤ), Int.natCast_dvd_natCast]; exact hndvd
  have hval_u : v.intValuation (u : 𝓞 K) = 1 := v.intValuation_eq_one_iff.mpr hnotmem
  have hk : k = padicValNat p m := Nat.factorization_def m hp
  have hcast : (m : 𝓞 K) = (p : 𝓞 K) ^ k * (u : 𝓞 K) := by exact_mod_cast hmul.symm
  rw [hcast, map_mul, map_pow, vFin_intVal_prime e p hp, hval_u, mul_one, ← hk]
  have hpow : ∀ j : ℕ, WithZero.exp (-1 : ℤ) ^ j = WithZero.exp (-(j : ℤ)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← WithZero.exp_add]; congr 1; push_cast; ring
  exact hpow k

lemma vFin_val_eq {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (p : ℕ) (hp : p.Prime) {q : ℚ} (hq : q ≠ 0) :
    (vFin e p hp).valuation K (q : K) = WithZero.exp (-(padicValRat p q)) := by
  have : Fact p.Prime := ⟨hp⟩
  let v := vFin e p hp
  have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hden0 : q.den ≠ 0 := q.den_nz
  have hqeq : (q : K) = (algebraMap (𝓞 K) K (q.num : 𝓞 K)) / (algebraMap (𝓞 K) K (q.den : 𝓞 K)) := by
    have : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    conv_lhs => rw [this]
    simp
  rw [hqeq, map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
  have hval_num : v.intValuation (q.num : 𝓞 K) = WithZero.exp (-(padicValInt p q.num : ℤ)) := by
    have hnat : v.intValuation (q.num.natAbs : 𝓞 K) = WithZero.exp (-(padicValNat p q.num.natAbs : ℤ)) :=
      vFin_intVal_nat e p hp (Int.natAbs_ne_zero.mpr hnum0)
    have hpad : padicValInt p q.num = padicValNat p q.num.natAbs := rfl
    rw [hpad, ← hnat, ← Int.cast_natCast q.num.natAbs]
    rcases Int.natAbs_eq q.num with h | h
    · exact congrArg (fun z : ℤ => v.intValuation (z : 𝓞 K)) h
    · have hneg : q.num = -(q.num.natAbs : ℤ) := by omega
      conv_lhs => rw [hneg, Int.cast_neg, Valuation.map_neg]
  rw [hval_num, vFin_intVal_nat e p hp hden0, padicValRat_def]
  rw [← WithZero.exp_sub]
  congr 1; ring

lemma vFin_completion_val {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (p : ℕ) (hp : p.Prime) {q : ℚ} (hq : q ≠ 0) :
    Valued.v (algebraMap K ((vFin e p hp).adicCompletion K) (q : K)) = WithZero.exp (-(padicValRat p q)) :=
  ((vFin e p hp).valuedAdicCompletion_eq_valuation' (q : K)).trans (vFin_val_eq e p hp hq)

lemma withZero_exp_isSquare_iff (z : ℤ) : IsSquare (WithZero.exp z) ↔ Even z := by
  constructor
  · rintro ⟨y, hy⟩
    cases y with
    | zero => simp at hy
    | coe a =>
      have h1 : WithZero.exp z = WithZero.exp (Multiplicative.toAdd a + Multiplicative.toAdd a) := by
        rw [hy, WithZero.exp_add]; rfl
      have h2 : z = Multiplicative.toAdd a + Multiplicative.toAdd a :=
        Multiplicative.ofAdd.injective (WithZero.coe_injective h1)
      exact ⟨Multiplicative.toAdd a, h2⟩
  · rintro ⟨w, rfl⟩
    exact ⟨WithZero.exp w, (WithZero.exp_add w w).symm⟩

lemma valued_eq_exp_of_ne_zero {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {x : v.adicCompletion K} (hx : x ≠ 0) :
    ∃ z : ℤ, Valued.v x = WithZero.exp z := by
  have hne : Valued.v x ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
  cases h : Valued.v x with
  | zero => exact absurd h hne
  | coe a => exact ⟨Multiplicative.toAdd a, rfl⟩

noncomputable def resHom {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (p : ℕ) (hp : p.Prime) : (vFin e p hp).adicCompletionIntegers K →+* ZMod p := by
  let v := vFin e p hp
  have hvalK : ∀ k : K, Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
    fun k => v.valuedAdicCompletion_eq_valuation' k
  let f : ℤ →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    ((IsLocalRing.residue _).comp (algebraMap (𝓞 K) (v.adicCompletionIntegers K))).comp (eO e).toRingHom
  have hker : RingHom.ker f = Ideal.span {(p : ℤ)} := by
    ext m
    simp only [RingHom.mem_ker, f, RingHom.coe_comp, Function.comp_apply,
      IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    change ¬ Valued.v (((algebraMap (𝓞 K) (v.adicCompletionIntegers K) (m : 𝓞 K)) :
        v.adicCompletion K)) = 1 ↔ _
    have hval : Valued.v (((algebraMap (𝓞 K) (v.adicCompletionIntegers K) (m : 𝓞 K)) :
        v.adicCompletion K)) = v.intValuation (m : 𝓞 K) := by
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
      change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (m : 𝓞 K))) = _
      rw [hvalK, HeightOneSpectrum.valuation_of_algebraMap]
    rw [hval, v.intValuation_eq_one_iff, not_not, mem_vFin_iff e p hp m, Ideal.mem_span_singleton]
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hopen : IsOpen {u : v.adicCompletion K | Valued.v (u - x.1) < 1} := by
      rw [isOpen_iff_mem_nhds]; intro a ha; rw [Valued.mem_nhds]
      refine ⟨1, fun b hb => ?_⟩
      change Valued.v (b - x.1) < 1
      have hba : Valued.v (b - a) < 1 := by simpa [Valuation.restrict_lt_iff] using hb
      rw [show b - x.1 = (b - a) + (a - x.1) by ring]
      exact lt_of_le_of_lt (map_add_le_max Valued.v _ _) (max_lt hba ha)
    obtain ⟨z, hzx⟩ := (HeightOneSpectrum.denseRange_algebraMap K v).exists_mem_open hopen ⟨x.1, by simp⟩
    have hzx : Valued.v (algebraMap K (v.adicCompletion K) z - x.1) < 1 := hzx
    have hz_le : v.valuation K z ≤ 1 := by
      rw [← hvalK, show algebraMap K (v.adicCompletion K) z =
        (algebraMap K (v.adicCompletion K) z - x.1) + x.1 by ring]
      exact le_trans (map_add_le_max Valued.v _ _) (max_le hzx.le x.2)
    have hz_mem : z ∈ v.valuationSubringAtPrime K := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]; exact hz_le
    obtain ⟨a, b, hb, hzab⟩ := hz_mem
    have hb_not : b ∉ v.asIdeal := hb
    have : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hb_ne : Ideal.Quotient.mk v.asIdeal b ≠ 0 := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal b)⁻¹
    have hbb' : b * b' - 1 ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hb', mul_inv_cancel₀ hb_ne, sub_self]
    refine ⟨(eO e).symm (a * b'), ?_⟩
    change IsLocalRing.residue _ (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (eO e ((eO e).symm (a * b')))) =
      IsLocalRing.residue _ x
    rw [RingEquiv.apply_symm_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    apply ne_of_lt
    change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * b')) - x.1) < 1
    rw [show algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * b')) - x.1 =
      algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * b') - z) +
        (algebraMap K (v.adicCompletion K) z - x.1) by rw [map_sub]; ring]
    refine lt_of_le_of_lt (map_add_le_max Valued.v _ _) (max_lt ?_ hzx)
    rw [hvalK]
    have hb0 : algebraMap (𝓞 K) K b ≠ 0 := fun h => hb_not <| by
      have : b = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h)
      rw [this]; exact v.asIdeal.zero_mem
    have hsub : algebraMap (𝓞 K) K (a * b') - z =
        algebraMap (𝓞 K) K (a * (b * b' - 1)) / algebraMap (𝓞 K) K b := by
      have hz' : z = algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b := by simpa [div_eq_mul_inv] using hzab
      rw [hz', map_mul, map_mul, map_sub, map_mul, map_one]; field_simp [hb0]
    rw [hsub, map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      v.intValuation_eq_one_iff.mpr hb_not, div_one, HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact v.asIdeal.mul_mem_left a hbb'
  let eqv : ℤ ⧸ Ideal.span {(p : ℤ)} ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  exact ((Int.quotientSpanNatEquivZMod p).toRingHom.comp eqv.symm.toRingHom).comp (IsLocalRing.residue _)

lemma resHom_eq_zero_iff {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (p : ℕ) (hp : p.Prime) (x : (vFin e p hp).adicCompletionIntegers K) :
    resHom e p hp x = 0 ↔ Valued.v x.1 < 1 := by
  have hker : resHom e p hp x = 0 ↔ IsLocalRing.residue _ x = 0 := by
    rw [resHom]
    simp only [RingHom.coe_comp, Function.comp_apply]
    change (Int.quotientSpanNatEquivZMod p) _ = 0 ↔ _
    rw [map_eq_zero_iff _ (RingEquiv.injective _)]
    change (_ : _ ≃+* _) _ = 0 ↔ _
    rw [map_eq_zero_iff _ (RingEquiv.injective _)]
  rw [hker, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact ⟨fun h => lt_of_le_of_ne x.2 h, ne_of_lt⟩

lemma resHom_isSquare_of_isSquare {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (p : ℕ) (hp : p.Prime) {w : (vFin e p hp).adicCompletion K} (hw : Valued.v w ≤ 1)
    (hsq : IsSquare w) : IsSquare (resHom e p hp ⟨w, hw⟩) := by
  obtain ⟨t, ht⟩ := hsq
  have ht1 : Valued.v t ≤ 1 := by
    by_contra hgt; push Not at hgt
    have : 1 < Valued.v w := by rw [ht, map_mul]; exact one_lt_mul'' hgt hgt
    exact not_lt_of_ge hw this
  refine ⟨resHom e p hp ⟨t, ht1⟩, ?_⟩
  rw [← map_mul]; congr 1; exact Subtype.ext ht

end PlacesOfK

/- Section 5: Local Monsky constraints and main theorem -/

section LocalMonsky

open NumberField IsDedekindDomain

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma vFin_completion_val_nat {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (p : ℕ) (hp : p.Prime) {m : ℕ} (hm : m ≠ 0) :
    Valued.v (m : (vFin e p hp).adicCompletion K) = WithZero.exp (-(padicValNat p m : ℤ)) := by
  have hq : algebraMap K ((vFin e p hp).adicCompletion K) ((m : ℚ) : K) = (m : (vFin e p hp).adicCompletion K) := by
    rw [map_ratCast, Rat.cast_natCast]
  rw [← hq, vFin_completion_val e p hp (Nat.cast_ne_zero.mpr hm), ← padicValRat_of_nat]

lemma vFin_completion_val_nat_one {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (p : ℕ) (hp : p.Prime) {m : ℕ} (hm : ¬ p ∣ m) :
    Valued.v (m : (vFin e p hp).adicCompletion K) = 1 := by
  have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero p)
  rw [vFin_completion_val_nat e p hp hm0, padicValNat.eq_zero_of_not_dvd hm]; simp

lemma LocalKummer.map {L M : Type*} [Field L] [Field M] (ψ : L →+* M) {n : ℕ} {D₁ D₂ : L}
    (h : LocalKummer L (n : L) D₁ D₂) : LocalKummer M (n : M) (ψ D₁) (ψ D₂) := by
  have hsq : ∀ {a : L}, IsSquare a → IsSquare (ψ a) := fun ⟨u, hu⟩ => ⟨ψ u, by rw [← map_mul, hu]⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x, y, hyeq, hy0, h1, h2, h3⟩
  · exact Or.inl ⟨hsq h1, hsq h2⟩
  · exact Or.inr (Or.inl ⟨by simpa using hsq h1, by simpa using hsq h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by simpa using hsq h1, by simpa [map_ofNat] using hsq h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using hsq h1, by simpa [map_ofNat] using hsq h2⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨ψ x, ψ y, ?_, (map_ne_zero_iff ψ ψ.injective).mpr hy0,
      by simpa using hsq h1, by simpa using hsq h2, by simpa using hsq h3⟩)))
    have := congrArg ψ hyeq; simpa [map_pow, map_mul, map_sub, map_add, map_natCast] using this

lemma local_inf_pos {n : ℕ} (hn : n ≠ 0) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : d₂ ≠ 0)
    (h : LocalKummer ℝ (n : ℝ) d₁ d₂) : 0 < d₂ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnn : ∀ {a : ℝ}, IsSquare a → 0 ≤ a := fun ⟨u, hu⟩ => hu ▸ mul_self_nonneg u
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨x, _, _, _, h1, _, h3⟩
  · exact lt_of_le_of_ne (hnn h2) hd₂.symm
  · linarith [hnn h1]
  · have := hnn h2; exact lt_of_le_of_ne (by linarith) hd₂.symm
  · have := hnn h1; nlinarith
  · have hx0 : 0 ≤ x := by have := hnn h1; nlinarith
    have hxn : 0 < x + (n : ℝ) := by linarith
    have := hnn h3
    by_contra hle; push Not at hle
    have hd2_neg : d₂ < 0 := lt_of_le_of_ne hle hd₂
    have : d₁ * d₂ * (x + (n : ℝ)) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd₁ hd2_neg) hxn
    linarith

lemma val_add_of_lt {L : Type*} [Ring L] {v : Valuation L (WithZero (Multiplicative ℤ))} {a b : L}
    (h : v a < v b) : v (a + b) = v b :=
  le_antisymm (le_trans (v.map_add a b) (max_le h.le le_rfl)) <| by
    by_contra hlt; push Not at hlt
    have hb : v b ≤ max (v (a + b)) (v (-a)) := by
      simpa [add_sub_cancel_left] using v.map_add (a + b) (-a)
    rw [v.map_neg] at hb
    exact not_lt_of_ge hb (max_lt hlt h)

lemma val_sub_of_lt {L : Type*} [Ring L] {v : Valuation L (WithZero (Multiplicative ℤ))} {a b : L}
    (h : v b < v a) : v (a - b) = v a := by
  rw [sub_eq_add_neg, add_comm]
  exact val_add_of_lt (by rwa [v.map_neg])

lemma val_isSquare_mul_cancel {a b : WithZero (Multiplicative ℤ)} (ha : a ≠ 0)
    (hab : IsSquare (a * b)) (ha2 : IsSquare a) : IsSquare b := by
  rcases hab with ⟨u, hu⟩; rcases ha2 with ⟨v, hv⟩
  have hv0 : v ≠ 0 := fun h0 => ha (by rw [hv, h0, mul_zero])
  refine ⟨u / v, ?_⟩
  have h1 : a * b = a * (u / v * (u / v)) := by
    rw [hu, hv]; field_simp [hv0]
  exact mul_left_cancel₀ ha h1

lemma isSquare_exp_of_sq_eq_cube {a b : ℤ} (h : WithZero.exp b * WithZero.exp b = WithZero.exp a ^ 3) :
    Even a := by
  have h1 : WithZero.exp (b + b) = WithZero.exp (a + a + a) := by
    rw [WithZero.exp_add, h, pow_succ, pow_succ, pow_one, WithZero.exp_add, WithZero.exp_add]
  have h2 : b + b = a + a + a := Multiplicative.ofAdd.injective (WithZero.coe_injective h1)
  exact ⟨b - a, by omega⟩

lemma local_two_even {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    {n : ℕ} (hodd : Odd n) {d₁ d₂ : ℚ} (hd₁ : d₁ ≠ 0)
    (h : LocalKummer ((vFin e 2 Nat.prime_two).adicCompletion K) (n : _)
      (algebraMap K _ (d₁ : K)) (algebraMap K _ (d₂ : K))) :
    Even (padicValRat 2 d₁) := by
  let v := vFin e 2 Nat.prime_two
  let L := v.adicCompletion K
  set D₁ : L := algebraMap K L (d₁ : K)
  have hD₁_val : Valued.v D₁ = WithZero.exp (-(padicValRat 2 d₁)) := vFin_completion_val e 2 Nat.prime_two hd₁
  suffices hsq : IsSquare (Valued.v D₁) by
    rw [hD₁_val, withZero_exp_isSquare_iff, even_neg] at hsq; exact hsq
  have hn_ndvd : ¬ 2 ∣ n := Nat.odd_iff.mp hodd |> fun h2 => by omega
  have hval_n : Valued.v (n : L) = 1 := vFin_completion_val_nat_one e 2 Nat.prime_two hn_ndvd
  have hvsq : ∀ {w : L}, IsSquare w → IsSquare (Valued.v w) := fun ⟨u, hu⟩ => ⟨Valued.v u, by rw [← map_mul, hu]⟩
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨x, y, hyeq, hy0, h1, _, _⟩
  · exact hvsq h1
  · simpa [Valuation.map_neg] using hvsq h1
  · have := hvsq h1; rwa [map_mul, hval_n, one_mul] at this
  · have := hvsq h1; rwa [map_mul, Valuation.map_neg, hval_n, one_mul] at this
  · have hx0 : x ≠ 0 := fun h0 => hy0 (sq_eq_zero_iff.mp (by rw [hyeq, h0]; ring))
    have hD1x : IsSquare (Valued.v x * Valued.v D₁) := by rw [mul_comm, ← map_mul]; exact hvsq h1
    suffices hxsq : IsSquare (Valued.v x) by
      exact val_isSquare_mul_cancel (by rwa [ne_eq, Valuation.zero_iff]) hD1x hxsq
    rcases lt_trichotomy (Valued.v x) 1 with hlt | heq | hgt
    · have h1' : Valued.v (x - (n : L)) = 1 := by
        rw [sub_eq_add_neg, val_add_of_lt (by rw [Valuation.map_neg, hval_n]; exact hlt), Valuation.map_neg, hval_n]
      have h2' : Valued.v (x + (n : L)) = 1 := by rw [val_add_of_lt (by rw [hval_n]; exact hlt), hval_n]
      refine ⟨Valued.v y, ?_⟩
      have := congrArg Valued.v hyeq
      rw [sq, map_mul, map_mul, map_mul, h1', h2', mul_one, mul_one] at this
      exact this.symm
    · rw [heq]; exact ⟨1, (mul_one 1).symm⟩
    · have h1' : Valued.v (x - (n : L)) = Valued.v x := val_sub_of_lt (by rw [hval_n]; exact hgt)
      have h2' : Valued.v (x + (n : L)) = Valued.v x := by rw [add_comm]; exact val_add_of_lt (by rw [hval_n]; exact hgt)
      obtain ⟨a, ha⟩ := valued_eq_exp_of_ne_zero v hx0
      obtain ⟨b, hb⟩ := valued_eq_exp_of_ne_zero v hy0
      have hcube : WithZero.exp b * WithZero.exp b = WithZero.exp a ^ 3 := by
        have := congrArg Valued.v hyeq
        rw [sq, map_mul, map_mul, map_mul, h1', h2', ha, hb] at this
        simpa [pow_succ, pow_one, mul_assoc] using this
      rw [ha, withZero_exp_isSquare_iff]; exact isSquare_exp_of_sq_eq_cube hcube

lemma local_good_even {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : ¬ p ∣ n) {d₁ d₂ : ℚ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (h : LocalKummer ((vFin e p hp).adicCompletion K) (n : _)
      (algebraMap K _ (d₁ : K)) (algebraMap K _ (d₂ : K))) :
    Even (padicValRat p d₁) ∧ Even (padicValRat p d₂) := by
  let v := vFin e p hp
  let L := v.adicCompletion K
  set D₁ : L := algebraMap K L (d₁ : K)
  set D₂ : L := algebraMap K L (d₂ : K)
  have hD₁_val : Valued.v D₁ = WithZero.exp (-(padicValRat p d₁)) := vFin_completion_val e p hp hd₁
  have hD₂_val : Valued.v D₂ = WithZero.exp (-(padicValRat p d₂)) := vFin_completion_val e p hp hd₂
  suffices hsq : IsSquare (Valued.v D₁) ∧ IsSquare (Valued.v D₂) by
    rw [hD₁_val, hD₂_val, withZero_exp_isSquare_iff, withZero_exp_isSquare_iff, even_neg, even_neg] at hsq
    exact hsq
  have hval_n : Valued.v (n : L) = 1 := vFin_completion_val_nat_one e p hp hpn
  have hval_2 : Valued.v (2 : L) = 1 := by
    have h2ndvd : ¬ p ∣ 2 := fun h2 => hp2 (le_antisymm (Nat.le_of_dvd (by decide) h2) hp.two_le)
    simpa using vFin_completion_val_nat_one e p hp h2ndvd
  have hvsq : ∀ {w : L}, IsSquare w → IsSquare (Valued.v w) := fun ⟨u, hu⟩ => ⟨Valued.v u, by rw [← map_mul, hu]⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x, y, hyeq, hy0, h1, h2, _⟩
  · exact ⟨hvsq h1, hvsq h2⟩
  · exact ⟨by simpa [Valuation.map_neg] using hvsq h1,
      by have := hvsq h2; rwa [map_mul, Valuation.map_neg, hval_n, one_mul] at this⟩
  · exact ⟨by have := hvsq h1; rwa [map_mul, hval_n, one_mul] at this,
      by have := hvsq h2; rwa [map_mul, hval_2, one_mul] at this⟩
  · exact ⟨by have := hvsq h1; rwa [map_mul, Valuation.map_neg, hval_n, one_mul] at this,
      by have := hvsq h2; rwa [map_mul, map_mul, Valuation.map_neg, hval_2, hval_n, one_mul, one_mul] at this⟩
  · have hx0 : x ≠ 0 := fun h0 => hy0 (sq_eq_zero_iff.mp (by rw [hyeq, h0]; ring))
    have hxn0 : x - (n : L) ≠ 0 := fun h0 => hy0 (sq_eq_zero_iff.mp (by rw [hyeq, h0]; ring))
    have hD1x : IsSquare (Valued.v x * Valued.v D₁) := by rw [mul_comm, ← map_mul]; exact hvsq h1
    have hD2x : IsSquare (Valued.v (x - (n : L)) * Valued.v D₂) := by rw [mul_comm, ← map_mul]; exact hvsq h2
    suffices hxx : IsSquare (Valued.v x) ∧ IsSquare (Valued.v (x - (n : L))) by
      exact ⟨val_isSquare_mul_cancel (by rwa [ne_eq, Valuation.zero_iff]) hD1x hxx.1,
        val_isSquare_mul_cancel (by rwa [ne_eq, Valuation.zero_iff]) hD2x hxx.2⟩
    by_cases hgt : 1 < Valued.v x
    · have h1' : Valued.v (x - (n : L)) = Valued.v x := val_sub_of_lt (by rw [hval_n]; exact hgt)
      have h2' : Valued.v (x + (n : L)) = Valued.v x := by rw [add_comm]; exact val_add_of_lt (by rw [hval_n]; exact hgt)
      obtain ⟨a, ha⟩ := valued_eq_exp_of_ne_zero v hx0
      obtain ⟨b, hb⟩ := valued_eq_exp_of_ne_zero v hy0
      have hcube : WithZero.exp b * WithZero.exp b = WithZero.exp a ^ 3 := by
        have := congrArg Valued.v hyeq
        rw [sq, map_mul, map_mul, map_mul, h1', h2', ha, hb] at this
        simpa [pow_succ, pow_one, mul_assoc] using this
      have hsqx : IsSquare (Valued.v x) := by rw [ha, withZero_exp_isSquare_iff]; exact isSquare_exp_of_sq_eq_cube hcube
      exact ⟨hsqx, h1'.symm ▸ hsqx⟩
    · push Not at hgt
      have hvy : Valued.v y * Valued.v y = Valued.v x * Valued.v (x - (n : L)) * Valued.v (x + (n : L)) := by
        have := congrArg Valued.v hyeq; simpa [sq, map_mul] using this
      by_cases hlt1 : Valued.v x < 1
      · have h1' : Valued.v (x - (n : L)) = 1 := by
          rw [sub_eq_add_neg, val_add_of_lt (by rw [Valuation.map_neg, hval_n]; exact hlt1), Valuation.map_neg, hval_n]
        have h2' : Valued.v (x + (n : L)) = 1 := by rw [val_add_of_lt (by rw [hval_n]; exact hlt1), hval_n]
        rw [h1', h2', mul_one, mul_one] at hvy
        exact ⟨⟨Valued.v y, hvy.symm⟩, ⟨1, by rw [h1', mul_one]⟩⟩
      · have hvx : Valued.v x = 1 := le_antisymm hgt (not_lt.mp hlt1)
        refine ⟨⟨1, by rw [hvx, mul_one]⟩, ?_⟩
        by_cases hlt2 : Valued.v (x - (n : L)) < 1
        · have h2' : Valued.v (x + (n : L)) = 1 := by
            have h2n : Valued.v (2 * (n : L)) = 1 := by rw [map_mul, hval_2, hval_n, mul_one]
            rw [show x + (n : L) = (x - (n : L)) + 2 * (n : L) by ring,
              val_add_of_lt (by rw [h2n]; exact hlt2), h2n]
          rw [hvx, h2', one_mul, mul_one] at hvy
          exact ⟨Valued.v y, hvy.symm⟩
        · have hvxn : Valued.v (x - (n : L)) ≤ 1 := by
            rw [sub_eq_add_neg]; exact le_trans (map_add_le_max Valued.v _ _) (max_le hgt (by rw [Valuation.map_neg, hval_n]))
          have : Valued.v (x - (n : L)) = 1 := le_antisymm hvxn (not_lt.mp hlt2)
          exact ⟨1, by rw [this, mul_one]⟩

noncomputable def qchar (p : ℕ) (a : ZMod p) : ZMod 2 := if IsSquare a then 0 else 1

lemma qchar_mul {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    qchar p (a * b) = qchar p a + qchar p b := by
  have hchar : ∀ x : ZMod p, x ≠ 0 → (legendreSym p x.val = 1 ↔ IsSquare x) ∧
      (legendreSym p x.val = -1 ↔ ¬ IsSquare x) := fun x hx => by
    have hcast : ((x.val : ℤ) : ZMod p) = x := by simp
    refine ⟨?_, ?_⟩
    · rw [legendreSym.eq_one_iff p (by rwa [hcast]), hcast]
    · rw [legendreSym.eq_neg_one_iff p, hcast]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hmul : legendreSym p (a * b).val = legendreSym p a.val * legendreSym p b.val := by
    rw [ZMod.val_mul, Int.natCast_emod, ← legendreSym.mod, Nat.cast_mul, legendreSym.mul]
  simp only [qchar]
  by_cases h1 : IsSquare a <;> by_cases h2 : IsSquare b
  · rw [if_pos h1, if_pos h2, if_pos (h1.mul h2)]; decide
  · have h3 : ¬ IsSquare (a * b) := by
      rw [← (hchar _ hab).2, hmul, (hchar _ ha).1.mpr h1, (hchar _ hb).2.mpr h2]; norm_num
    rw [if_pos h1, if_neg h2, if_neg h3]; decide
  · have h3 : ¬ IsSquare (a * b) := by
      rw [← (hchar _ hab).2, hmul, (hchar _ ha).2.mpr h1, (hchar _ hb).1.mpr h2]; norm_num
    rw [if_neg h1, if_pos h2, if_neg h3]; decide
  · have h3 : IsSquare (a * b) := by
      rw [← (hchar _ hab).1, hmul, (hchar _ ha).2.mpr h1, (hchar _ hb).2.mpr h2]; norm_num
    rw [if_neg h1, if_neg h2, if_pos h3]; decide

lemma qchar_prod {p : ℕ} [Fact p.Prime] (T : Finset ℕ) (hT : ∀ q ∈ T, ¬ p ∣ q) :
    qchar p (∏ q ∈ T, (q : ZMod p)) = ∑ q ∈ T, if jacobiSym (q : ℤ) p = -1 then (1 : ZMod 2) else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [qchar]
  | insert a s ha ih =>
    have ha0 : (a : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hT a (Finset.mem_insert_self a s)
    have hs0 : (∏ q ∈ s, (q : ZMod p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hT q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, qchar_mul ha0 hs0,
      ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))]
    congr 1
    simp only [qchar, ZMod.nonsquare_iff_jacobiSym_eq_neg_one, Int.cast_natCast]
    by_cases hsq : IsSquare (a : ZMod p) <;> simp [hsq]

lemma row_eq_qchar (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ q % 8 = 3)
    (u : S → ZMod 2) {p : ℕ} (hpS : p ∈ S) :
    let ext (w : S → ZMod 2) (i : ℕ) := if h : i ∈ S then w ⟨i, h⟩ else 0
    let n' := ∏ q ∈ S.erase p, q
    let a := ∏ q ∈ S.erase p, if ext u q = 1 then q else 1
    (∑ q ∈ S, if jacobiSym (q : ℤ) p = -1 then ext u p + ext u q else 0) =
      u ⟨p, hpS⟩ * qchar p (n' : ZMod p) + qchar p (a : ZMod p) := by
  intro ext n' a
  have hp : p.Prime := (hS p hpS).1
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ∀ q ∈ S.erase p, ¬ p ∣ q := fun q hq hdiv => by
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hqprime : q.Prime := (hS q (Finset.mem_erase.mp hq).2).1
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hqprime).mp hdiv).symm
  have hjac_pp : jacobiSym (p : ℤ) p ≠ -1 := by
    have h0 : jacobiSym (p : ℤ) p = 0 := jacobiSym.eq_zero_iff.mpr ⟨hp.ne_zero, by simpa using hp.ne_one⟩
    rw [h0]; decide
  have hsplit : (∑ q ∈ S, if jacobiSym (q : ℤ) p = -1 then ext u p + ext u q else 0) =
      ∑ q ∈ S.erase p, if jacobiSym (q : ℤ) p = -1 then u ⟨p, hpS⟩ + ext u q else 0 := by
    rw [← Finset.add_sum_erase _ _ hpS, if_neg hjac_pp, zero_add]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [ext, hpS]
  rw [hsplit]
  have hsum_split : (∑ q ∈ S.erase p, if jacobiSym (q : ℤ) p = -1 then u ⟨p, hpS⟩ + ext u q else 0) =
      u ⟨p, hpS⟩ * (∑ q ∈ S.erase p, if jacobiSym (q : ℤ) p = -1 then (1 : ZMod 2) else 0) +
      (∑ q ∈ S.erase p, if jacobiSym (q : ℤ) p = -1 then ext u q else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [hsum_split]
  have h1 : qchar p (n' : ZMod p) = ∑ q ∈ S.erase p, if jacobiSym (q : ℤ) p = -1 then (1 : ZMod 2) else 0 := by
    simpa [n', Nat.cast_prod] using qchar_prod (S.erase p) hndvd
  have h2 : qchar p (a : ZMod p) = ∑ q ∈ S.erase p, if jacobiSym (q : ℤ) p = -1 then ext u q else 0 := by
    have hndvd' : ∀ q ∈ (S.erase p).filter (fun q => ext u q = 1), ¬ p ∣ q :=
      fun q hq => hndvd q (Finset.mem_filter.mp hq).1
    have ha_eq : (a : ZMod p) = ∏ q ∈ (S.erase p).filter (fun q => ext u q = 1), (q : ZMod p) := by
      simp only [a, Nat.cast_prod, ← Finset.prod_filter]
    rw [ha_eq, qchar_prod _ hndvd', Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases zmod2_eq_zero_or_one (ext u q) with h | h <;> simp [h]
  rw [h1, h2]

lemma monsky_rows_of_zmod {p n' a₁ a₂ : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hpn' : ¬ p ∣ n') (hpa₁ : ¬ p ∣ a₁) (hpa₂ : ¬ p ∣ a₂) {up vp2 : ZMod 2}
    (hcase :
      (up = 0 ∧ vp2 = 0 ∧ IsSquare (a₁ : ZMod p) ∧ IsSquare (a₂ : ZMod p)) ∨
      (up = 0 ∧ vp2 = 1 ∧ IsSquare (-(a₁ : ZMod p)) ∧ IsSquare (-(n' : ZMod p) * (a₂ : ZMod p))) ∨
      (up = 1 ∧ vp2 = 0 ∧ IsSquare ((n' : ZMod p) * (a₁ : ZMod p)) ∧ IsSquare (2 * (a₂ : ZMod p))) ∨
      (up = 1 ∧ vp2 = 1 ∧ IsSquare (-(n' : ZMod p) * (a₁ : ZMod p)) ∧ IsSquare (-2 * (n' : ZMod p) * (a₂ : ZMod p)))) :
    vp2 = up * qchar p (n' : ZMod p) + qchar p (a₁ : ZMod p) ∧
    up = vp2 * qchar p (n' : ZMod p) + qchar p (a₂ : ZMod p) + vp2 := by
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hA₁0 : (a₁ : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hA₂0 : (a₂ : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hN'0 : (n' : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h20 : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h2 => hp2 (le_antisymm (Nat.le_of_dvd (by decide) h2) hp.two_le)
  have hm10 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hqm1 : qchar p (-1 : ZMod p) = 1 := if_neg (by rw [ZMod.exists_sq_eq_neg_one_iff]; omega)
  have hq2 : qchar p (2 : ZMod p) = 1 := if_neg (by rw [ZMod.exists_sq_eq_two_iff hp2]; omega)
  have hadd1_eq0 : ∀ x : ZMod 2, 1 + x = 0 → x = 1 := fun x hx => by
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · exact absurd hx (by decide)
    · rfl
  rcases hcase with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩
  · simp [qchar, h1, h2]
  · have hq1 : qchar p (a₁ : ZMod p) = 1 := hadd1_eq0 _ <| by
      rw [← hqm1, ← qchar_mul hm10 hA₁0]; simpa [qchar] using h1
    have hq2' : qchar p (n' : ZMod p) + qchar p (a₂ : ZMod p) = 1 := hadd1_eq0 _ <| by
      rw [← hqm1, ← qchar_mul hN'0 hA₂0, ← qchar_mul hm10 (mul_ne_zero hN'0 hA₂0)]
      simpa [qchar, mul_assoc] using h2
    rw [zero_mul, zero_add, one_mul, hq1, hq2']; exact ⟨rfl, by decide⟩
  · have hq1 : qchar p (n' : ZMod p) + qchar p (a₁ : ZMod p) = 0 := by
      rw [← qchar_mul hN'0 hA₁0]; exact if_pos h1
    have hq2' : qchar p (a₂ : ZMod p) = 1 := hadd1_eq0 _ <| by
      rw [← hq2, ← qchar_mul h20 hA₂0]; exact if_pos h2
    rw [one_mul, zero_mul, zero_add, add_zero, hq1, hq2']; exact ⟨rfl, rfl⟩
  · have hq1 : qchar p (n' : ZMod p) + qchar p (a₁ : ZMod p) = 1 := hadd1_eq0 _ <| by
      rw [← hqm1, ← qchar_mul hN'0 hA₁0, ← qchar_mul hm10 (mul_ne_zero hN'0 hA₁0)]
      simpa [qchar, mul_assoc] using h1
    have hq2' : qchar p (n' : ZMod p) + qchar p (a₂ : ZMod p) = 0 := by
      have h0 : qchar p (((-1 : ZMod p) * 2) * ((n' : ZMod p) * (a₂ : ZMod p))) = 0 := by
        simpa [qchar, mul_assoc] using h2
      rw [qchar_mul (mul_ne_zero hm10 h20) (mul_ne_zero hN'0 hA₂0), qchar_mul hm10 h20,
        qchar_mul hN'0 hA₂0, hqm1, hq2, show (1 : ZMod 2) + 1 = 0 by decide, zero_add] at h0
      exact h0
    rw [one_mul, hq1, hq2', zero_add]; exact ⟨rfl, rfl⟩

def MonskyZModCase (p n' a₁ a₂ : ℕ) (up vp2 : ZMod 2) : Prop :=
  (up = 0 ∧ vp2 = 0 ∧ IsSquare (a₁ : ZMod p) ∧ IsSquare (a₂ : ZMod p)) ∨
  (up = 0 ∧ vp2 = 1 ∧ IsSquare (-(a₁ : ZMod p)) ∧ IsSquare (-(n' : ZMod p) * (a₂ : ZMod p))) ∨
  (up = 1 ∧ vp2 = 0 ∧ IsSquare ((n' : ZMod p) * (a₁ : ZMod p)) ∧ IsSquare (2 * (a₂ : ZMod p))) ∨
  (up = 1 ∧ vp2 = 1 ∧ IsSquare (-(n' : ZMod p) * (a₁ : ZMod p)) ∧ IsSquare (-2 * (n' : ZMod p) * (a₂ : ZMod p)))

lemma zmod_sq_cancel {p : ℕ} [Fact p.Prime] {u w : ZMod p} (hu0 : u ≠ 0) (hu : IsSquare u) (huw : IsSquare (u * w)) :
    IsSquare w := by
  obtain ⟨s, hs⟩ := hu; obtain ⟨t, ht⟩ := huw
  have hs0 : s ≠ 0 := fun h0 => hu0 (by rw [hs, h0, mul_zero])
  exact ⟨t / s, by field_simp [hs0]; linear_combination ht - w * hs⟩

lemma local_bad_5a {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    {p n' a₁ a₂ : ℕ} (hp : p.Prime) (hpn' : ¬ p ∣ n') (hpa₁ : ¬ p ∣ a₁) (hpa₂ : ¬ p ∣ a₂)
    (up vp2 : ZMod 2) {x y : (vFin e p hp).adicCompletion K} {k b : ℤ} (hk0 : 0 ≤ k)
    (hk : Valued.v x = WithZero.exp k) (hb : Valued.v y = WithZero.exp b)
    (hyeq : y ^ 2 = x * (x - ((p * n' : ℕ) : _)) * (x + ((p * n' : ℕ) : _)))
    (h1 : IsSquare (((if up = 1 then (p : (vFin e p hp).adicCompletion K) else 1) * (a₁ : _)) * x))
    (h2 : IsSquare (((if vp2 = 1 then (p : (vFin e p hp).adicCompletion K) else 1) * (a₂ : _)) * (x - ((p * n' : ℕ) : _)))) :
    MonskyZModCase p n' a₁ a₂ up vp2 := by
  have : Fact p.Prime := ⟨hp⟩
  let vp := vFin e p hp; let L := vp.adicCompletion K; let R := vp.adicCompletionIntegers K
  let res : R →+* ZMod p := resHom e p hp
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hval_p : Valued.v (p : L) = WithZero.exp (-1 : ℤ) := by
    rw [vFin_completion_val_nat e p hp hp.ne_zero, padicValNat_self]; rfl
  have hval_n' : Valued.v (n' : L) = 1 := vFin_completion_val_nat_one e p hp hpn'
  have hval_a₁ : Valued.v (a₁ : L) = 1 := vFin_completion_val_nat_one e p hp hpa₁
  have hval_a₂ : Valued.v (a₂ : L) = 1 := vFin_completion_val_nat_one e p hp hpa₂
  set nL : L := ((p * n' : ℕ) : L)
  have hval_n : Valued.v nL = WithZero.exp (-1 : ℤ) := by
    dsimp only [nL]; rw [Nat.cast_mul, map_mul, hval_p, hval_n', mul_one]
  set D₁ : L := (if up = 1 then (p : L) else 1) * (a₁ : L)
  set D₂ : L := (if vp2 = 1 then (p : L) else 1) * (a₂ : L)
  change IsSquare (D₁ * x) at h1; change IsSquare (D₂ * (x - nL)) at h2
  have hvsq : ∀ {w : L}, IsSquare w → IsSquare (Valued.v w) := fun ⟨t, ht⟩ => ⟨Valued.v t, by rw [← map_mul, ht]⟩
  have hnot_sq_m1 : ¬ IsSquare (WithZero.exp (-1 : ℤ)) := by rw [withZero_exp_isSquare_iff]; decide
  have hgt : Valued.v nL < Valued.v x := by rw [hval_n, hk]; exact WithZero.exp_lt_exp.mpr (by omega)
  have h1' : Valued.v (x - nL) = Valued.v x := val_sub_of_lt hgt
  have h2' : Valued.v (x + nL) = Valued.v x := by rw [add_comm]; exact val_add_of_lt hgt
  have hcube : WithZero.exp b * WithZero.exp b = WithZero.exp k ^ 3 := by
    have := congrArg Valued.v hyeq
    rw [sq, map_mul, map_mul, map_mul, h1', h2', hk, hb] at this
    simpa [pow_succ, pow_one, mul_assoc] using this
  have hkeven : Even k := isSquare_exp_of_sq_eq_cube hcube
  have hxsq : IsSquare (Valued.v x) := by rw [hk, withZero_exp_isSquare_iff]; exact hkeven
  have hvx0 : Valued.v x ≠ 0 := by rw [hk]; simp
  have hD1_sq : IsSquare (Valued.v D₁) := val_isSquare_mul_cancel hvx0 (by rw [mul_comm, ← map_mul]; exact hvsq h1) hxsq
  have hD2_sq : IsSquare (Valued.v D₂) := val_isSquare_mul_cancel (h1'.symm ▸ hvx0)
    (by rw [mul_comm, ← map_mul]; exact hvsq h2) (h1'.symm ▸ hxsq)
  have hu : up = 0 := by
    rcases zmod2_eq_zero_or_one up with h | h
    · exact h
    · simp only [D₁, h, ↓reduceIte, map_mul, hval_p, hval_a₁, mul_one] at hD1_sq; exact absurd hD1_sq hnot_sq_m1
  have hv : vp2 = 0 := by
    rcases zmod2_eq_zero_or_one vp2 with h | h
    · exact h
    · simp only [D₂, h, ↓reduceIte, map_mul, hval_p, hval_a₂, mul_one] at hD2_sq; exact absurd hD2_sq hnot_sq_m1
  obtain ⟨mZ, hmZ⟩ := hkeven
  set m : ℕ := mZ.toNat
  have hm_eq : (m : ℤ) = mZ := Int.toNat_of_nonneg (by omega)
  have hpow_p : ∀ j : ℕ, Valued.v ((p : L) ^ j) = WithZero.exp (-(j : ℤ)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, ih, hval_p, ← WithZero.exp_add]; congr 1; push_cast; ring
  set pm : L := (p : L) ^ m
  set w : L := x * pm ^ 2
  have hpm2_val : Valued.v (pm ^ 2) = WithZero.exp (-k) := by
    have hpm2 : pm ^ 2 = (p : L) ^ (2 * m) := by simp only [pm, ← pow_mul, mul_comm]
    rw [hpm2, hpow_p (2 * m)]; congr 1; push_cast; omega
  have hw_val : Valued.v w = 1 := by rw [map_mul, hk, hpm2_val, ← WithZero.exp_add, add_neg_cancel]; rfl
  set w₁ : L := (x - nL) * pm ^ 2
  have hw1_val : Valued.v w₁ = 1 := by rw [map_mul, h1', ← map_mul]; exact hw_val
  have hpm_le : Valued.v (nL * pm ^ 2) < 1 := by
    rw [map_mul, hval_n, hpm2_val, ← WithZero.exp_add]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hw1_res : res ⟨w₁, hw1_val.le⟩ = res ⟨w, hw_val.le⟩ := by
    rw [← sub_eq_zero, ← map_sub, resHom_eq_zero_iff]
    change Valued.v (w₁ - w) < 1
    rw [show w₁ - w = -(nL * pm ^ 2) by simp only [w₁, w]; ring, Valuation.map_neg]; exact hpm_le
  have hw_res0 : res ⟨w, hw_val.le⟩ ≠ 0 := by rw [Ne, resHom_eq_zero_iff]; exact not_lt_of_ge hw_val.ge
  have hw_res_sq : IsSquare (res ⟨w, hw_val.le⟩) := by
    have hw3 : IsSquare (w * w₁ * ((x + nL) * pm ^ 2)) :=
      ⟨y * pm ^ 3, by simp only [w, w₁]; linear_combination -pm ^ 6 * hyeq⟩
    have hw2_val : Valued.v ((x + nL) * pm ^ 2) = 1 := by rw [map_mul, h2', ← map_mul]; exact hw_val
    have hw2_res : res ⟨(x + nL) * pm ^ 2, hw2_val.le⟩ = res ⟨w, hw_val.le⟩ := by
      rw [← sub_eq_zero, ← map_sub, resHom_eq_zero_iff]
      change Valued.v ((x + nL) * pm ^ 2 - w) < 1
      rw [show (x + nL) * pm ^ 2 - w = nL * pm ^ 2 by simp only [w]; ring]; exact hpm_le
    have hprod_le : Valued.v (w * w₁ * ((x + nL) * pm ^ 2)) ≤ 1 := by
      rw [map_mul, map_mul, hw_val, hw1_val, hw2_val, mul_one, mul_one]
    have hsq3 := resHom_isSquare_of_isSquare e p hp hprod_le hw3
    have hprod_eq : res ⟨w * w₁ * ((x + nL) * pm ^ 2), hprod_le⟩ =
        res ⟨w, hw_val.le⟩ * res ⟨w, hw_val.le⟩ * res ⟨w, hw_val.le⟩ := by
      have : (⟨w * w₁ * ((x + nL) * pm ^ 2), hprod_le⟩ : R) =
          ⟨w, hw_val.le⟩ * ⟨w₁, hw1_val.le⟩ * ⟨(x + nL) * pm ^ 2, hw2_val.le⟩ := Subtype.ext rfl
      rw [this, map_mul, map_mul, hw1_res, hw2_res]
    rw [hprod_eq] at hsq3
    obtain ⟨t, ht⟩ := hsq3
    exact ⟨t / res ⟨w, hw_val.le⟩, by field_simp [hw_res0]; linear_combination ht⟩
  have hres_nat : ∀ (j : ℕ) (hj : Valued.v (j : L) ≤ 1), res ⟨(j : L), hj⟩ = (j : ZMod p) := fun j hj => by
    have : (⟨(j : L), hj⟩ : R) = (j : R) := Subtype.ext (by simp)
    rw [this, map_natCast]
  have h1w : IsSquare ((a₁ : L) * w) := by
    rw [show D₁ = (a₁ : L) by simp [D₁, hu]] at h1
    obtain ⟨t, ht⟩ := h1; exact ⟨t * pm, by simp only [w]; linear_combination pm ^ 2 * ht⟩
  have h2w : IsSquare ((a₂ : L) * w₁) := by
    rw [show D₂ = (a₂ : L) by simp [D₂, hv]] at h2
    obtain ⟨t, ht⟩ := h2; exact ⟨t * pm, by simp only [w₁]; linear_combination pm ^ 2 * ht⟩
  have h1r : IsSquare (res ⟨w, hw_val.le⟩ * (a₁ : ZMod p)) := by
    have hs := resHom_isSquare_of_isSquare e p hp (by rw [map_mul, hval_a₁, hw_val, mul_one]) h1w
    have : (⟨(a₁ : L) * w, _⟩ : R) = ⟨(a₁ : L), hval_a₁.le⟩ * ⟨w, hw_val.le⟩ := Subtype.ext rfl
    rw [this, map_mul, hres_nat a₁ hval_a₁.le, mul_comm] at hs; exact hs
  have h2r : IsSquare (res ⟨w, hw_val.le⟩ * (a₂ : ZMod p)) := by
    have hs := resHom_isSquare_of_isSquare e p hp (by rw [map_mul, hval_a₂, hw1_val, mul_one]) h2w
    have : (⟨(a₂ : L) * w₁, _⟩ : R) = ⟨(a₂ : L), hval_a₂.le⟩ * ⟨w₁, hw1_val.le⟩ := Subtype.ext rfl
    rw [this, map_mul, hres_nat a₂ hval_a₂.le, hw1_res, mul_comm] at hs; exact hs
  exact Or.inl ⟨hu, hv, zmod_sq_cancel hw_res0 hw_res_sq h1r, zmod_sq_cancel hw_res0 hw_res_sq h2r⟩

lemma local_bad_5b {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    {p n' a₁ a₂ : ℕ} (hp : p.Prime) (hpn' : ¬ p ∣ n') (hpa₁ : ¬ p ∣ a₁) (hpa₂ : ¬ p ∣ a₂)
    (up vp2 : ZMod 2) {x y : (vFin e p hp).adicCompletion K} {k b : ℤ} (hk2 : k ≤ -2)
    (hk : Valued.v x = WithZero.exp k) (hb : Valued.v y = WithZero.exp b)
    (hyeq : y ^ 2 = x * (x - ((p * n' : ℕ) : _)) * (x + ((p * n' : ℕ) : _)))
    (h1 : IsSquare (((if up = 1 then (p : (vFin e p hp).adicCompletion K) else 1) * (a₁ : _)) * x))
    (h2 : IsSquare (((if vp2 = 1 then (p : (vFin e p hp).adicCompletion K) else 1) * (a₂ : _)) * (x - ((p * n' : ℕ) : _))))
    (h3 : IsSquare (((if up = 1 then (p : (vFin e p hp).adicCompletion K) else 1) * (a₁ : _)) *
      ((if vp2 = 1 then (p : (vFin e p hp).adicCompletion K) else 1) * (a₂ : _)) * (x + ((p * n' : ℕ) : _)))) :
    MonskyZModCase p n' a₁ a₂ up vp2 := by
  have : Fact p.Prime := ⟨hp⟩
  let vp := vFin e p hp; let L := vp.adicCompletion K; let R := vp.adicCompletionIntegers K
  let res : R →+* ZMod p := resHom e p hp
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hpL0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hval_p : Valued.v (p : L) = WithZero.exp (-1 : ℤ) := by
    rw [vFin_completion_val_nat e p hp hp.ne_zero, padicValNat_self]; rfl
  have hval_n' : Valued.v (n' : L) = 1 := vFin_completion_val_nat_one e p hp hpn'
  have hval_a₁ : Valued.v (a₁ : L) = 1 := vFin_completion_val_nat_one e p hp hpa₁
  have hval_a₂ : Valued.v (a₂ : L) = 1 := vFin_completion_val_nat_one e p hp hpa₂
  set nL : L := ((p * n' : ℕ) : L)
  have hn_eq : nL = (p : L) * (n' : L) := Nat.cast_mul p n'
  have hval_n : Valued.v nL = WithZero.exp (-1 : ℤ) := by rw [hn_eq, map_mul, hval_p, hval_n', mul_one]
  set D₁ : L := (if up = 1 then (p : L) else 1) * (a₁ : L)
  set D₂ : L := (if vp2 = 1 then (p : L) else 1) * (a₂ : L)
  change IsSquare (D₁ * x) at h1; change IsSquare (D₂ * (x - nL)) at h2; change IsSquare (D₁ * D₂ * (x + nL)) at h3
  have hvsq : ∀ {w : L}, IsSquare w → IsSquare (Valued.v w) := fun ⟨t, ht⟩ => ⟨Valued.v t, by rw [← map_mul, ht]⟩
  have hnot_sq_m1 : ¬ IsSquare (WithZero.exp (-1 : ℤ)) := by rw [withZero_exp_isSquare_iff]; decide
  have hsq_drop_p : ∀ {w : L}, IsSquare (w * (p : L) ^ 2) → IsSquare w := fun {w} ⟨t, ht⟩ =>
    ⟨t / (p : L), by rw [div_mul_div_comm, ← sq, ← sq, eq_div_iff (pow_ne_zero 2 hpL0)]; simpa [sq] using ht⟩
  have hlt : Valued.v x < Valued.v nL := by rw [hk, hval_n]; exact WithZero.exp_lt_exp.mpr (by omega)
  have h1' : Valued.v (x - nL) = WithZero.exp (-1 : ℤ) := by
    rw [sub_eq_add_neg, val_add_of_lt (by rw [Valuation.map_neg]; exact hlt), Valuation.map_neg, hval_n]
  have h2' : Valued.v (x + nL) = WithZero.exp (-1 : ℤ) := by rw [val_add_of_lt hlt, hval_n]
  have hkeven : Even k := by
    have := congrArg Valued.v hyeq
    rw [sq, map_mul, map_mul, map_mul, hk, h1', h2', hb, ← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_add] at this
    have h2b : b + b = k + (-1) + (-1) := Multiplicative.ofAdd.injective (WithZero.coe_injective this)
    exact ⟨b + 1, by omega⟩
  have hxsq : IsSquare (Valued.v x) := by rw [hk, withZero_exp_isSquare_iff]; exact hkeven
  have hD1_sq : IsSquare (Valued.v D₁) := val_isSquare_mul_cancel (by rw [hk]; simp)
    (by rw [mul_comm, ← map_mul]; exact hvsq h1) hxsq
  have hD2_psq : IsSquare (WithZero.exp (-1 : ℤ) * Valued.v D₂) := by
    have := hvsq h2; rwa [map_mul, h1', mul_comm] at this
  have hu : up = 0 := by
    rcases zmod2_eq_zero_or_one up with h | h
    · exact h
    · simp only [D₁, h, ↓reduceIte, map_mul, hval_p, hval_a₁, mul_one] at hD1_sq; exact absurd hD1_sq hnot_sq_m1
  have hv : vp2 = 1 := by
    rcases zmod2_eq_zero_or_one vp2 with h | h
    · simp only [D₂, h, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, one_mul, hval_a₂, mul_one] at hD2_psq
      exact absurd hD2_psq hnot_sq_m1
    · exact h
  set w₁ : L := (x - nL) / (p : L)
  set w₂ : L := (x + nL) / (p : L)
  have hw1_val : Valued.v w₁ = 1 := by rw [map_div₀, h1', hval_p, div_self (by simp)]
  have hw2_val : Valued.v w₂ = 1 := by rw [map_div₀, h2', hval_p, div_self (by simp)]
  have hxp_lt : Valued.v (x / (p : L)) < 1 := by
    rw [map_div₀, hk, hval_p, ← WithZero.exp_sub]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hres_nat : ∀ (j : ℕ) (hj : Valued.v (j : L) ≤ 1), res ⟨(j : L), hj⟩ = (j : ZMod p) := fun j hj => by
    have : (⟨(j : L), hj⟩ : R) = (j : R) := Subtype.ext (by simp)
    rw [this, map_natCast]
  have hw1_res : res ⟨w₁, hw1_val.le⟩ = -(n' : ZMod p) := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← hres_nat n' hval_n'.le, ← map_add, resHom_eq_zero_iff]
    change Valued.v (w₁ + (n' : L)) < 1
    rwa [show w₁ + (n' : L) = x / (p : L) by simp only [w₁, hn_eq]; rw [sub_div, mul_div_cancel_left₀ _ hpL0, sub_add_cancel]]
  have hw2_res : res ⟨w₂, hw2_val.le⟩ = (n' : ZMod p) := by
    rw [← sub_eq_zero, ← hres_nat n' hval_n'.le, ← map_sub, resHom_eq_zero_iff]
    change Valued.v (w₂ - (n' : L)) < 1
    rwa [show w₂ - (n' : L) = x / (p : L) by simp only [w₂, hn_eq]; rw [add_div, mul_div_cancel_left₀ _ hpL0, add_sub_cancel_right]]
  have h2w : IsSquare ((a₂ : L) * w₁) := by
    rw [show D₂ = (p : L) * (a₂ : L) by simp [D₂, hv]] at h2
    refine hsq_drop_p ?_
    rwa [show (a₂ : L) * w₁ * (p : L) ^ 2 = (p : L) * (a₂ : L) * (x - nL) by
      simp only [w₁]; rw [show (a₂ : L) * ((x - nL) / (p : L)) * (p : L) ^ 2 =
        (p : L) * (a₂ : L) * ((x - nL) / (p : L) * (p : L)) by ring, div_mul_cancel₀ _ hpL0]]
  have h3w : IsSquare ((a₁ : L) * (a₂ : L) * w₂) := by
    rw [show D₁ = (a₁ : L) by simp [D₁, hu], show D₂ = (p : L) * (a₂ : L) by simp [D₂, hv]] at h3
    refine hsq_drop_p ?_
    rwa [show (a₁ : L) * (a₂ : L) * w₂ * (p : L) ^ 2 = (a₁ : L) * ((p : L) * (a₂ : L)) * (x + nL) by
      simp only [w₂]; rw [show (a₁ : L) * (a₂ : L) * ((x + nL) / (p : L)) * (p : L) ^ 2 =
        (a₁ : L) * ((p : L) * (a₂ : L)) * ((x + nL) / (p : L) * (p : L)) by ring, div_mul_cancel₀ _ hpL0]]
  have h2r : IsSquare (-(n' : ZMod p) * (a₂ : ZMod p)) := by
    have hs := resHom_isSquare_of_isSquare e p hp (by rw [map_mul, hval_a₂, hw1_val, mul_one]) h2w
    have : (⟨(a₂ : L) * w₁, _⟩ : R) = ⟨(a₂ : L), hval_a₂.le⟩ * ⟨w₁, hw1_val.le⟩ := Subtype.ext rfl
    rw [this, map_mul, hres_nat a₂ hval_a₂.le, hw1_res, mul_comm] at hs; exact hs
  have h3r : IsSquare ((n' : ZMod p) * (a₂ : ZMod p) * (a₁ : ZMod p)) := by
    have hs := resHom_isSquare_of_isSquare e p hp
      (by rw [map_mul, map_mul, hval_a₁, hval_a₂, hw2_val, mul_one, mul_one]) h3w
    have : (⟨(a₁ : L) * (a₂ : L) * w₂, _⟩ : R) =
        ⟨(a₁ : L), hval_a₁.le⟩ * ⟨(a₂ : L), hval_a₂.le⟩ * ⟨w₂, hw2_val.le⟩ := Subtype.ext rfl
    rw [this, map_mul, map_mul, hres_nat a₁ hval_a₁.le, hres_nat a₂ hval_a₂.le, hw2_res] at hs
    convert hs using 1; ring
  have hN'0 : (n' : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hA₂0 : (a₂ : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h1r : IsSquare (-(a₁ : ZMod p)) := by
    have hmul := h2r.mul h3r
    have : (-(n' : ZMod p) * (a₂ : ZMod p)) * ((n' : ZMod p) * (a₂ : ZMod p) * (a₁ : ZMod p)) =
        ((n' : ZMod p) * (a₂ : ZMod p)) ^ 2 * (-(a₁ : ZMod p)) := by ring
    rw [this] at hmul
    exact zmod_sq_cancel (pow_ne_zero 2 (mul_ne_zero hN'0 hA₂0)) ⟨_, sq _⟩ hmul
  exact Or.inr (Or.inl ⟨hu, hv, h1r, h2r⟩)

lemma local_bad_5c {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    {p n' a₁ a₂ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn' : ¬ p ∣ n') (hpa₁ : ¬ p ∣ a₁) (hpa₂ : ¬ p ∣ a₂)
    (up vp2 : ZMod 2) {x y : (vFin e p hp).adicCompletion K} {b : ℤ} (hy0 : y ≠ 0)
    (hk : Valued.v x = WithZero.exp (-1 : ℤ)) (hb : Valued.v y = WithZero.exp b)
    (hyeq : y ^ 2 = x * (x - ((p * n' : ℕ) : _)) * (x + ((p * n' : ℕ) : _)))
    (h1 : IsSquare (((if up = 1 then (p : (vFin e p hp).adicCompletion K) else 1) * (a₁ : _)) * x))
    (h2 : IsSquare (((if vp2 = 1 then (p : (vFin e p hp).adicCompletion K) else 1) * (a₂ : _)) * (x - ((p * n' : ℕ) : _))))
    (h3 : IsSquare (((if up = 1 then (p : (vFin e p hp).adicCompletion K) else 1) * (a₁ : _)) *
      ((if vp2 = 1 then (p : (vFin e p hp).adicCompletion K) else 1) * (a₂ : _)) * (x + ((p * n' : ℕ) : _)))) :
    MonskyZModCase p n' a₁ a₂ up vp2 := by
  have : Fact p.Prime := ⟨hp⟩
  let vp := vFin e p hp; let L := vp.adicCompletion K; let R := vp.adicCompletionIntegers K
  let res : R →+* ZMod p := resHom e p hp
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hpL0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hval_p : Valued.v (p : L) = WithZero.exp (-1 : ℤ) := by
    rw [vFin_completion_val_nat e p hp hp.ne_zero, padicValNat_self]; rfl
  have hval_n' : Valued.v (n' : L) = 1 := vFin_completion_val_nat_one e p hp hpn'
  have hval_a₁ : Valued.v (a₁ : L) = 1 := vFin_completion_val_nat_one e p hp hpa₁
  have hval_a₂ : Valued.v (a₂ : L) = 1 := vFin_completion_val_nat_one e p hp hpa₂
  have hval_2 : Valued.v (2 : L) = 1 := by
    have h2ndvd : ¬ p ∣ 2 := fun h2 => hp2 (le_antisymm (Nat.le_of_dvd (by decide) h2) hp.two_le)
    simpa using vFin_completion_val_nat_one e p hp h2ndvd
  set nL : L := ((p * n' : ℕ) : L)
  have hn_eq : nL = (p : L) * (n' : L) := Nat.cast_mul p n'
  set D₁ : L := (if up = 1 then (p : L) else 1) * (a₁ : L)
  set D₂ : L := (if vp2 = 1 then (p : L) else 1) * (a₂ : L)
  change IsSquare (D₁ * x) at h1; change IsSquare (D₂ * (x - nL)) at h2; change IsSquare (D₁ * D₂ * (x + nL)) at h3
  have hvsq : ∀ {w : L}, IsSquare w → IsSquare (Valued.v w) := fun ⟨t, ht⟩ => ⟨Valued.v t, by rw [← map_mul, ht]⟩
  have hnot_sq_m1 : ¬ IsSquare (WithZero.exp (-1 : ℤ)) := by rw [withZero_exp_isSquare_iff]; decide
  have hsq_drop_p : ∀ {w : L}, IsSquare (w * (p : L) ^ 2) → IsSquare w := fun {w} ⟨t, ht⟩ =>
    ⟨t / (p : L), by rw [div_mul_div_comm, ← sq, ← sq, eq_div_iff (pow_ne_zero 2 hpL0)]; simpa [sq] using ht⟩
  have hres_nat : ∀ (j : ℕ) (hj : Valued.v (j : L) ≤ 1), res ⟨(j : L), hj⟩ = (j : ZMod p) := fun j hj => by
    have : (⟨(j : L), hj⟩ : R) = (j : R) := Subtype.ext (by simp)
    rw [this, map_natCast]
  have hD1_psq : IsSquare (WithZero.exp (-1 : ℤ) * Valued.v D₁) := by
    have := hvsq h1; rwa [map_mul, hk, mul_comm] at this
  have hu : up = 1 := by
    rcases zmod2_eq_zero_or_one up with h | h
    · simp only [D₁, h, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, one_mul, hval_a₁, mul_one] at hD1_psq
      exact absurd hD1_psq hnot_sq_m1
    · exact h
  set t : L := x / (p : L)
  have ht_val : Valued.v t = 1 := by rw [map_div₀, hk, hval_p, div_self (by simp)]
  have htn_le : Valued.v (t - (n' : L)) ≤ 1 := by
    rw [sub_eq_add_neg]; exact le_trans (map_add_le_max Valued.v _ _) (max_le ht_val.le (by rw [Valuation.map_neg, hval_n']))
  have htp_le : Valued.v (t + (n' : L)) ≤ 1 :=
    le_trans (map_add_le_max Valued.v _ _) (max_le ht_val.le hval_n'.le)
  have hx_eq : x = (p : L) * t := by simp only [t]; field_simp [hpL0]
  have hxn_eq : x - nL = (p : L) * (t - (n' : L)) := by simp only [t, hn_eq]; field_simp [hpL0]
  have hxp_eq : x + nL = (p : L) * (t + (n' : L)) := by simp only [t, hn_eq]; field_simp [hpL0]
  have h2n'_val : Valued.v (2 * (n' : L)) = 1 := by rw [map_mul, hval_2, hval_n', mul_one]
  have hD1 : D₁ = (p : L) * (a₁ : L) := by simp [D₁, hu]
  have h1t : IsSquare ((a₁ : L) * t) := by
    rw [hD1, hx_eq] at h1; refine hsq_drop_p ?_; convert h1 using 1; ring
  have hN'0 : (n' : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hA₁0 : (a₁ : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  by_cases htn_lt : Valued.v (t - (n' : L)) < 1
  · have htp_val : Valued.v (t + (n' : L)) = 1 := by
      rw [show t + (n' : L) = (t - (n' : L)) + 2 * (n' : L) by ring,
        val_add_of_lt (by rw [h2n'_val]; exact htn_lt), h2n'_val]
    have htn0 : t - (n' : L) ≠ 0 := fun h0 => hy0 (sq_eq_zero_iff.mp (by rw [hyeq, hxn_eq, h0]; ring))
    obtain ⟨c, hc⟩ := valued_eq_exp_of_ne_zero vp htn0
    have hxn_sq : IsSquare (Valued.v (x - nL)) := by
      have := congrArg Valued.v hyeq
      rw [sq, map_mul, map_mul, map_mul, hxn_eq, hxp_eq, hx_eq, map_mul, map_mul, map_mul,
        hval_p, ht_val, htp_val, mul_one, hc, hb,
        ← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_add] at this
      have h2b : b + b = -1 + (-1 + c) + -1 := Multiplicative.ofAdd.injective (WithZero.coe_injective this)
      rw [hxn_eq, map_mul, hval_p, hc, ← WithZero.exp_add, withZero_exp_isSquare_iff]
      exact ⟨b + 1, by omega⟩
    have hD2_sq : IsSquare (Valued.v D₂) := val_isSquare_mul_cancel
      (by rw [hxn_eq, map_mul]; exact mul_ne_zero (by rw [hval_p]; simp) (by rwa [ne_eq, Valuation.zero_iff]))
      (by rw [mul_comm, ← map_mul]; exact hvsq h2) hxn_sq
    have hv : vp2 = 0 := by
      rcases zmod2_eq_zero_or_one vp2 with h | h
      · exact h
      · simp only [D₂, h, ↓reduceIte, map_mul, hval_p, hval_a₂, mul_one] at hD2_sq; exact absurd hD2_sq hnot_sq_m1
    have ht_res : res ⟨t, ht_val.le⟩ = (n' : ZMod p) := by
      rw [← sub_eq_zero, ← hres_nat n' hval_n'.le, ← map_sub, resHom_eq_zero_iff]; exact htn_lt
    have htp_res : res ⟨t + (n' : L), htp_val.le⟩ = 2 * (n' : ZMod p) := by
      have : (⟨t + (n' : L), htp_val.le⟩ : R) = ⟨t, ht_val.le⟩ + ⟨(n' : L), hval_n'.le⟩ := Subtype.ext rfl
      rw [this, map_add, ht_res, hres_nat n' hval_n'.le, two_mul]
    have h3t : IsSquare ((a₁ : L) * (a₂ : L) * (t + (n' : L))) := by
      rw [hD1, show D₂ = (a₂ : L) by simp [D₂, hv], hxp_eq] at h3; refine hsq_drop_p ?_; convert h3 using 1; ring
    have h1r : IsSquare ((n' : ZMod p) * (a₁ : ZMod p)) := by
      have hs := resHom_isSquare_of_isSquare e p hp (by rw [map_mul, hval_a₁, ht_val, mul_one]) h1t
      have : (⟨(a₁ : L) * t, _⟩ : R) = ⟨(a₁ : L), hval_a₁.le⟩ * ⟨t, ht_val.le⟩ := Subtype.ext rfl
      rw [this, map_mul, hres_nat a₁ hval_a₁.le, ht_res, mul_comm] at hs; exact hs
    have h3r : IsSquare (((n' : ZMod p) * (a₁ : ZMod p)) * (2 * (a₂ : ZMod p))) := by
      have hs := resHom_isSquare_of_isSquare e p hp
        (by rw [map_mul, map_mul, hval_a₁, hval_a₂, htp_val, mul_one, mul_one]) h3t
      have : (⟨(a₁ : L) * (a₂ : L) * (t + (n' : L)), _⟩ : R) =
          ⟨(a₁ : L), hval_a₁.le⟩ * ⟨(a₂ : L), hval_a₂.le⟩ * ⟨t + (n' : L), htp_val.le⟩ := Subtype.ext rfl
      rw [this, map_mul, map_mul, hres_nat a₁ hval_a₁.le, hres_nat a₂ hval_a₂.le, htp_res] at hs
      convert hs using 1; ring
    exact Or.inr (Or.inr (Or.inl ⟨hu, hv, h1r, zmod_sq_cancel (mul_ne_zero hN'0 hA₁0) h1r h3r⟩))
  · have htn_val : Valued.v (t - (n' : L)) = 1 := le_antisymm htn_le (not_lt.mp htn_lt)
    have htp_lt : Valued.v (t + (n' : L)) < 1 := by
      by_contra hge
      have htp_val : Valued.v (t + (n' : L)) = 1 := le_antisymm htp_le (not_lt.mp hge)
      have := congrArg Valued.v hyeq
      rw [sq, map_mul, map_mul, map_mul, hxn_eq, hxp_eq, hx_eq, map_mul, map_mul, map_mul,
        hval_p, ht_val, htn_val, htp_val, mul_one, hb,
        ← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_add] at this
      have h2b : b + b = -1 + -1 + -1 := Multiplicative.ofAdd.injective (WithZero.coe_injective this)
      omega
    have hxnv : Valued.v (x - nL) = WithZero.exp (-1 : ℤ) := by rw [hxn_eq, map_mul, hval_p, htn_val, mul_one]
    have hD2_psq : IsSquare (WithZero.exp (-1 : ℤ) * Valued.v D₂) := by
      have := hvsq h2; rwa [map_mul, hxnv, mul_comm] at this
    have hv : vp2 = 1 := by
      rcases zmod2_eq_zero_or_one vp2 with h | h
      · simp only [D₂, h, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, one_mul, hval_a₂, mul_one] at hD2_psq
        exact absurd hD2_psq hnot_sq_m1
      · exact h
    have ht_res : res ⟨t, ht_val.le⟩ = -(n' : ZMod p) := by
      rw [← sub_eq_zero, sub_neg_eq_add, ← hres_nat n' hval_n'.le, ← map_add, resHom_eq_zero_iff]
      exact htp_lt
    have htn_res : res ⟨t - (n' : L), htn_val.le⟩ = -2 * (n' : ZMod p) := by
      have : (⟨t - (n' : L), htn_val.le⟩ : R) = ⟨t, ht_val.le⟩ - ⟨(n' : L), hval_n'.le⟩ := Subtype.ext rfl
      rw [this, map_sub, ht_res, hres_nat n' hval_n'.le]; ring
    have h2t : IsSquare ((a₂ : L) * (t - (n' : L))) := by
      rw [show D₂ = (p : L) * (a₂ : L) by simp [D₂, hv], hxn_eq] at h2; refine hsq_drop_p ?_; convert h2 using 1; ring
    have h1r : IsSquare (-(n' : ZMod p) * (a₁ : ZMod p)) := by
      have hs := resHom_isSquare_of_isSquare e p hp (by rw [map_mul, hval_a₁, ht_val, mul_one]) h1t
      have : (⟨(a₁ : L) * t, _⟩ : R) = ⟨(a₁ : L), hval_a₁.le⟩ * ⟨t, ht_val.le⟩ := Subtype.ext rfl
      rw [this, map_mul, hres_nat a₁ hval_a₁.le, ht_res, mul_comm] at hs; exact hs
    have h2r : IsSquare (-2 * (n' : ZMod p) * (a₂ : ZMod p)) := by
      have hs := resHom_isSquare_of_isSquare e p hp (by rw [map_mul, hval_a₂, htn_val, mul_one]) h2t
      have : (⟨(a₂ : L) * (t - (n' : L)), _⟩ : R) = ⟨(a₂ : L), hval_a₂.le⟩ * ⟨t - (n' : L), htn_val.le⟩ := Subtype.ext rfl
      rw [this, map_mul, hres_nat a₂ hval_a₂.le, htn_res, mul_comm] at hs; exact hs
    exact Or.inr (Or.inr (Or.inr ⟨hu, hv, h1r, h2r⟩))

lemma local_bad_core {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    {p n' a₁ a₂ : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hpn' : ¬ p ∣ n') (hpa₁ : ¬ p ∣ a₁) (hpa₂ : ¬ p ∣ a₂) (up vp2 : ZMod 2)
    (hloc : let L := (vFin e p hp).adicCompletion K
      LocalKummer L ((p * n' : ℕ) : L)
        ((if up = 1 then (p : L) else 1) * (a₁ : L))
        ((if vp2 = 1 then (p : L) else 1) * (a₂ : L))) :
    vp2 = up * qchar p (n' : ZMod p) + qchar p (a₁ : ZMod p) ∧
    up = vp2 * qchar p (n' : ZMod p) + qchar p (a₂ : ZMod p) + vp2 := by
  apply monsky_rows_of_zmod hp hp8 hpn' hpa₁ hpa₂
  change MonskyZModCase p n' a₁ a₂ up vp2
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  let vp := vFin e p hp; let L := vp.adicCompletion K; let R := vp.adicCompletionIntegers K
  let res : R →+* ZMod p := resHom e p hp
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hpL0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hval_p : Valued.v (p : L) = WithZero.exp (-1 : ℤ) := by
    rw [vFin_completion_val_nat e p hp hp.ne_zero, padicValNat_self]; rfl
  have hval_n' : Valued.v (n' : L) = 1 := vFin_completion_val_nat_one e p hp hpn'
  have hval_a₁ : Valued.v (a₁ : L) = 1 := vFin_completion_val_nat_one e p hp hpa₁
  have hval_a₂ : Valued.v (a₂ : L) = 1 := vFin_completion_val_nat_one e p hp hpa₂
  have hval_2 : Valued.v (2 : L) = 1 := by
    have h2ndvd : ¬ p ∣ 2 := fun h2 => hp2 (le_antisymm (Nat.le_of_dvd (by decide) h2) hp.two_le)
    simpa using vFin_completion_val_nat_one e p hp h2ndvd
  have hval_n : Valued.v ((p * n' : ℕ) : L) = WithZero.exp (-1 : ℤ) := by
    rw [Nat.cast_mul, map_mul, hval_p, hval_n', mul_one]
  set D₁ : L := (if up = 1 then (p : L) else 1) * (a₁ : L)
  set D₂ : L := (if vp2 = 1 then (p : L) else 1) * (a₂ : L)
  change LocalKummer L ((p * n' : ℕ) : L) D₁ D₂ at hloc
  have hup_val : Valued.v D₁ = if up = 1 then WithZero.exp (-1 : ℤ) else 1 := by
    simp only [D₁, map_mul, hval_a₁, mul_one]; split_ifs <;> simp [hval_p]
  have hvp_val : Valued.v D₂ = if vp2 = 1 then WithZero.exp (-1 : ℤ) else 1 := by
    simp only [D₂, map_mul, hval_a₂, mul_one]; split_ifs <;> simp [hval_p]
  have hnot_sq_m1 : ¬ IsSquare (WithZero.exp (-1 : ℤ)) := by rw [withZero_exp_isSquare_iff]; decide
  have hup0 : IsSquare (Valued.v D₁) → up = 0 := fun hs => by
    rw [hup_val] at hs; rcases zmod2_eq_zero_or_one up with h | h
    · exact h
    · rw [if_pos h] at hs; exact absurd hs hnot_sq_m1
  have hvp0 : IsSquare (Valued.v D₂) → vp2 = 0 := fun hs => by
    rw [hvp_val] at hs; rcases zmod2_eq_zero_or_one vp2 with h | h
    · exact h
    · rw [if_pos h] at hs; exact absurd hs hnot_sq_m1
  have hup1 : IsSquare (WithZero.exp (-1 : ℤ) * Valued.v D₁) → up = 1 := fun hs => by
    rw [hup_val] at hs; rcases zmod2_eq_zero_or_one up with h | h
    · rw [if_neg (by rw [h]; decide), mul_one] at hs; exact absurd hs hnot_sq_m1
    · exact h
  have hvp1 : IsSquare (WithZero.exp (-1 : ℤ) * Valued.v D₂) → vp2 = 1 := fun hs => by
    rw [hvp_val] at hs; rcases zmod2_eq_zero_or_one vp2 with h | h
    · rw [if_neg (by rw [h]; decide), mul_one] at hs; exact absurd hs hnot_sq_m1
    · exact h
  have hvsq : ∀ {w : L}, IsSquare w → IsSquare (Valued.v w) := fun ⟨t, ht⟩ => ⟨Valued.v t, by rw [← map_mul, ht]⟩
  have hsq_drop_p : ∀ {w : L}, IsSquare (w * (p : L) ^ 2) → IsSquare w := fun {w} ⟨t, ht⟩ =>
    ⟨t / (p : L), by rw [div_mul_div_comm, ← sq, ← sq, eq_div_iff (pow_ne_zero 2 hpL0)]; simpa [sq] using ht⟩
  have hres_nat : ∀ (m : ℕ) (hm : Valued.v (m : L) ≤ 1), res ⟨(m : L), hm⟩ = (m : ZMod p) := fun m hm => by
    have : (⟨(m : L), hm⟩ : R) = (m : R) := Subtype.ext (by simp)
    rw [this, map_natCast]
  have hres_sq_nat : ∀ (m : ℕ), Valued.v (m : L) ≤ 1 → IsSquare (m : L) → IsSquare (m : ZMod p) := fun m hm hs => by
    rw [← hres_nat m hm]; exact resHom_isSquare_of_isSquare e p hp hm hs
  have hres_sq_neg_nat : ∀ (m : ℕ), Valued.v (-(m : L)) ≤ 1 → IsSquare (-(m : L)) → IsSquare (-(m : ZMod p)) :=
    fun m hm hs => by
      have : (⟨-(m : L), hm⟩ : R) = -(m : R) := Subtype.ext (by simp)
      have h1 := resHom_isSquare_of_isSquare e p hp hm hs
      rwa [this, map_neg, map_natCast] at h1
  rcases hloc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x, y, hyeq, hy0, h1, h2, h3⟩
  · have hu : up = 0 := hup0 (hvsq h1)
    have hv : vp2 = 0 := hvp0 (hvsq h2)
    rw [show D₁ = (a₁ : L) by simp [D₁, hu]] at h1
    rw [show D₂ = (a₂ : L) by simp [D₂, hv]] at h2
    exact Or.inl ⟨hu, hv, hres_sq_nat a₁ hval_a₁.le h1, hres_sq_nat a₂ hval_a₂.le h2⟩
  · have hu : up = 0 := hup0 (by have := hvsq h1; rwa [Valuation.map_neg] at this)
    have hv : vp2 = 1 := hvp1 (by have := hvsq h2; rwa [map_mul, Valuation.map_neg, hval_n] at this)
    rw [show -D₁ = -(a₁ : L) by simp [D₁, hu]] at h1
    rw [show -((p * n' : ℕ) : L) * D₂ = -((n' * a₂ : ℕ) : L) * (p : L) ^ 2 by
      simp only [D₂, hv, ↓reduceIte]; rw [Nat.cast_mul, Nat.cast_mul]; ring] at h2
    have h1r := hres_sq_neg_nat a₁ (by rw [Valuation.map_neg]; exact hval_a₁.le) h1
    have h2r := hres_sq_neg_nat (n' * a₂) (by rw [Valuation.map_neg, Nat.cast_mul, map_mul, hval_n', hval_a₂, mul_one]) (hsq_drop_p h2)
    exact Or.inr (Or.inl ⟨hu, hv, h1r, by simpa [Nat.cast_mul, neg_mul] using h2r⟩)
  · have hu : up = 1 := hup1 (by have := hvsq h1; rwa [map_mul, hval_n] at this)
    have hv : vp2 = 0 := hvp0 (by have := hvsq h2; rwa [map_mul, hval_2, one_mul] at this)
    rw [show ((p * n' : ℕ) : L) * D₁ = ((n' * a₁ : ℕ) : L) * (p : L) ^ 2 by
      simp only [D₁, hu, ↓reduceIte]; rw [Nat.cast_mul, Nat.cast_mul]; ring] at h1
    rw [show 2 * D₂ = ((2 * a₂ : ℕ) : L) by
      simp only [D₂, hv, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]; rw [Nat.cast_mul, Nat.cast_ofNat]; ring] at h2
    have h1r := hres_sq_nat (n' * a₁) (by rw [Nat.cast_mul, map_mul, hval_n', hval_a₁, mul_one]) (hsq_drop_p h1)
    have h2r := hres_sq_nat (2 * a₂) (by rw [Nat.cast_mul, Nat.cast_ofNat, map_mul, hval_2, hval_a₂, mul_one]) h2
    exact Or.inr (Or.inr (Or.inl ⟨hu, hv, by simpa [Nat.cast_mul] using h1r, by simpa [Nat.cast_mul] using h2r⟩))
  · have hu : up = 1 := hup1 (by have := hvsq h1; rwa [map_mul, Valuation.map_neg, hval_n] at this)
    have hv : vp2 = 1 := hvp1 (by
      have := hvsq h2; rwa [map_mul, map_mul, Valuation.map_neg, hval_2, one_mul, hval_n] at this)
    rw [show -((p * n' : ℕ) : L) * D₁ = -((n' * a₁ : ℕ) : L) * (p : L) ^ 2 by
      simp only [D₁, hu, ↓reduceIte]; rw [Nat.cast_mul, Nat.cast_mul]; ring] at h1
    rw [show -2 * ((p * n' : ℕ) : L) * D₂ = -((2 * n' * a₂ : ℕ) : L) * (p : L) ^ 2 by
      simp only [D₂, hv, ↓reduceIte]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; ring] at h2
    have h1r := hres_sq_neg_nat (n' * a₁) (by rw [Valuation.map_neg, Nat.cast_mul, map_mul, hval_n', hval_a₁, mul_one]) (hsq_drop_p h1)
    have h2r := hres_sq_neg_nat (2 * n' * a₂)
      (by rw [Valuation.map_neg, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, map_mul, map_mul, hval_2, hval_n', hval_a₂, mul_one, mul_one])
      (hsq_drop_p h2)
    exact Or.inr (Or.inr (Or.inr ⟨hu, hv, by simpa [Nat.cast_mul, neg_mul] using h1r,
      by simpa [Nat.cast_mul, mul_assoc, neg_mul] using h2r⟩))
  · have hx0 : x ≠ 0 := fun h0 => hy0 (sq_eq_zero_iff.mp (by rw [hyeq, h0]; ring))
    obtain ⟨k, hk⟩ := valued_eq_exp_of_ne_zero vp hx0
    obtain ⟨b, hb⟩ := valued_eq_exp_of_ne_zero vp hy0
    by_cases hk0 : 0 ≤ k
    · exact local_bad_5a e hp hpn' hpa₁ hpa₂ up vp2 hk0 hk hb hyeq h1 h2
    · by_cases hk2 : k ≤ -2
      · exact local_bad_5b e hp hpn' hpa₁ hpa₂ up vp2 hk2 hk hb hyeq h1 h2 h3
      · have hk1 : k = -1 := by omega
        exact local_bad_5c e hp hp2 hpn' hpa₁ hpa₂ up vp2 hy0 (hk1 ▸ hk) hb hyeq h1 h2 h3

lemma local_bad_monsky {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ q % 8 = 3) (u v : S → ZMod 2)
    (c₁ c₂ : ℚˣ) {p : ℕ} (hpS : p ∈ S)
    (hloc : let ext (w : S → ZMod 2) (i : ℕ) := if h : i ∈ S then w ⟨i, h⟩ else 0
      let D (w : S → ZMod 2) : ℚ := ∏ q ∈ S, if ext w q = 1 then (q : ℚ) else 1
      LocalKummer ((vFin e p (hS p hpS).1).adicCompletion K) ((∏ q ∈ S, q : ℕ) : _)
        (algebraMap K _ ((D u * (c₁ : ℚ) ^ 2 : ℚ) : K))
        (algebraMap K _ ((D v * (c₂ : ℚ) ^ 2 : ℚ) : K))) :
    let ext (w : S → ZMod 2) (i : ℕ) := if h : i ∈ S then w ⟨i, h⟩ else 0
    let row (x : ℕ → ZMod 2) := ∑ q ∈ S, if jacobiSym (q : ℤ) p = -1 then x p + x q else 0
    v ⟨p, hpS⟩ = row (ext u) ∧ u ⟨p, hpS⟩ = row (ext v) + v ⟨p, hpS⟩ := by
  intro ext row
  have hp : p.Prime := (hS p hpS).1
  have hp8 : p % 8 = 3 := (hS p hpS).2
  let L := (vFin e p hp).adicCompletion K
  set n' : ℕ := ∏ q ∈ S.erase p, q
  set a₁ : ℕ := ∏ q ∈ S.erase p, if ext u q = 1 then q else 1
  set a₂ : ℕ := ∏ q ∈ S.erase p, if ext v q = 1 then q else 1
  have hndvd_S : ∀ q ∈ S.erase p, ¬ p ∣ q := fun q hq hdiv =>
    (Finset.mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq hp (hS q (Finset.mem_erase.mp hq).2).1).mp hdiv).symm
  have hndvd_prod : ∀ (f : ℕ → ℕ), (∀ q ∈ S.erase p, ¬ p ∣ f q) → ¬ p ∣ ∏ q ∈ S.erase p, f q := fun f hf hdvd => by
    rw [hp.prime.dvd_finsetProd_iff] at hdvd; obtain ⟨q, hq, hqd⟩ := hdvd; exact hf q hq hqd
  have hpn' : ¬ p ∣ n' := hndvd_prod id hndvd_S
  have hpa₁ : ¬ p ∣ a₁ := hndvd_prod _ fun q hq => by
    by_cases h1 : ext u q = 1
    · rw [if_pos h1]; exact hndvd_S q hq
    · rw [if_neg h1]; exact hp.not_dvd_one
  have hpa₂ : ¬ p ∣ a₂ := hndvd_prod _ fun q hq => by
    by_cases h1 : ext v q = 1
    · rw [if_pos h1]; exact hndvd_S q hq
    · rw [if_neg h1]; exact hp.not_dvd_one
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hn_eq : (∏ q ∈ S, q : ℕ) = p * n' := (Finset.mul_prod_erase _ _ hpS).symm
  have hD_eq : ∀ (w : S → ZMod 2) (c : ℚˣ),
      algebraMap K L (((∏ q ∈ S, if ext w q = 1 then (q : ℚ) else 1) * (c : ℚ) ^ 2 : ℚ) : K) =
      ((if w ⟨p, hpS⟩ = 1 then (p : L) else 1) * ((∏ q ∈ S.erase p, if ext w q = 1 then q else 1 : ℕ) : L)) *
        (algebraMap K L ((c : ℚ) : K)) ^ 2 := fun w c => by
    rw [map_ratCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_prod, ← Finset.mul_prod_erase _ _ hpS, map_ratCast]
    simp only [ext, hpS, ↓reduceDIte]
    rw [Nat.cast_prod]
    congr 1; congr 1
    · split_ifs <;> simp
    · refine Finset.prod_congr rfl fun q _ => ?_; split_ifs <;> simp
  have hc₁0 : algebraMap K L ((c₁ : ℚ) : K) ≠ 0 := by rw [map_ratCast]; exact Rat.cast_ne_zero.mpr c₁.ne_zero
  have hc₂0 : algebraMap K L ((c₂ : ℚ) : K) ≠ 0 := by rw [map_ratCast]; exact Rat.cast_ne_zero.mpr c₂.ne_zero
  have hsq_drop : ∀ {w c : L}, c ≠ 0 → IsSquare (w * c ^ 2) → IsSquare w := fun {w c} hc ⟨t, ht⟩ =>
    ⟨t / c, by rw [div_mul_div_comm, ← sq, ← sq, eq_div_iff (pow_ne_zero 2 hc)]; simpa [sq] using ht⟩
  have hloc' : LocalKummer L ((p * n' : ℕ) : L)
      ((if u ⟨p, hpS⟩ = 1 then (p : L) else 1) * (a₁ : L))
      ((if v ⟨p, hpS⟩ = 1 then (p : L) else 1) * (a₂ : L)) := by
    dsimp only at hloc; rw [hn_eq, hD_eq u c₁, hD_eq v c₂] at hloc
    rcases hloc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x, y, hyeq, hy0, h1, h2, h3⟩
    · exact Or.inl ⟨hsq_drop hc₁0 h1, hsq_drop hc₂0 h2⟩
    · exact Or.inr (Or.inl ⟨hsq_drop hc₁0 (by convert h1 using 1; ring), hsq_drop hc₂0 (by convert h2 using 1; ring)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hsq_drop hc₁0 (by convert h1 using 1; ring), hsq_drop hc₂0 (by convert h2 using 1; ring)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hsq_drop hc₁0 (by convert h1 using 1; ring), hsq_drop hc₂0 (by convert h2 using 1; ring)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, y, hyeq, hy0,
        hsq_drop hc₁0 (by convert h1 using 1; ring),
        hsq_drop hc₂0 (by convert h2 using 1; ring),
        hsq_drop (mul_ne_zero hc₁0 hc₂0) (by convert h3 using 1; ring)⟩)))
  dsimp only [row]
  rw [row_eq_qchar S hS u hpS, row_eq_qchar S hS v hpS]
  exact local_bad_core e hp hp8 hpn' hpa₁ hpa₂ (u ⟨p, hpS⟩) (v ⟨p, hpS⟩) hloc'

lemma padicValNat_finset_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (T : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ T, f x ≠ 0) : padicValNat p (∏ x ∈ T, f x) = ∑ x ∈ T, padicValNat p (f x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_insert_of_mem hx)),
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

lemma rat_pos_squarefree_factor (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    {q : ℚ} (hq : 0 < q) (heven : ∀ p : ℕ, p.Prime → p ∉ S → Even (padicValRat p q)) :
    ∃ c : ℚˣ, q = (∏ p ∈ S, if (padicValRat p q : ZMod 2) = 1 then (p : ℚ) else 1) * (c : ℚ) ^ 2 := by
  set D : ℕ := ∏ p ∈ S, if (padicValRat p q : ZMod 2) = 1 then p else 1
  have hD_cast : (D : ℚ) = ∏ p ∈ S, if (padicValRat p q : ZMod 2) = 1 then (p : ℚ) else 1 := by
    simp only [D, Nat.cast_prod]; refine Finset.prod_congr rfl fun p _ => ?_; split_ifs <;> simp
  have hD_pos : 0 < D := Finset.prod_pos fun p hp => by
    by_cases h1 : (padicValRat p q : ZMod 2) = 1
    · rw [if_pos h1]; exact (hS p hp).pos
    · rw [if_neg h1]; exact one_pos
  have hD_qpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD_pos
  set r : ℚ := q / (D : ℚ)
  have hr_pos : 0 < r := div_pos hq hD_qpos
  have hre : ∀ p : ℕ, p.Prime → Even (padicValRat p r) := fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    have hr_val : padicValRat p r = padicValRat p q - padicValNat p D := by
      rw [show r = q / (D : ℚ) from rfl, padicValRat.div hq.ne' hD_qpos.ne', ← padicValRat_of_nat]
    rw [hr_val]
    have hD_val : padicValNat p D = if p ∈ S ∧ (padicValRat p q : ZMod 2) = 1 then 1 else 0 := by
      have hprod : padicValNat p D = ∑ x ∈ S, padicValNat p (if (padicValRat x q : ZMod 2) = 1 then x else 1) :=
        padicValNat_finset_prod S _ fun x hx => by
          by_cases h1 : (padicValRat x q : ZMod 2) = 1
          · rw [if_pos h1]; exact (hS x hx).ne_zero
          · rw [if_neg h1]; exact one_ne_zero
      rw [hprod]
      by_cases hpS : p ∈ S
      · rw [← Finset.add_sum_erase _ _ hpS]
        have hrest : ∑ x ∈ S.erase p, padicValNat p (if (padicValRat x q : ZMod 2) = 1 then x else 1) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            by_cases h1 : (padicValRat x q : ZMod 2) = 1
            · rw [if_pos h1]
              exact padicValNat.eq_zero_of_not_dvd fun hdiv =>
                (Finset.mem_erase.mp hx).1 ((Nat.prime_dvd_prime_iff_eq hp (hS x (Finset.mem_erase.mp hx).2)).mp hdiv).symm
            · rw [if_neg h1]; simp
        rw [hrest, add_zero]
        by_cases h1 : (padicValRat p q : ZMod 2) = 1
        · simp [hpS, h1]
        · simp [hpS, h1]
      · rw [if_neg (fun h => hpS h.1)]
        exact Finset.sum_eq_zero fun x hx => by
          by_cases h1 : (padicValRat x q : ZMod 2) = 1
          · rw [if_pos h1]
            exact padicValNat.eq_zero_of_not_dvd fun hdiv =>
              hpS (((Nat.prime_dvd_prime_iff_eq hp (hS x hx)).mp hdiv) ▸ hx)
          · rw [if_neg h1]; simp
    rw [hD_val]
    by_cases hpS : p ∈ S
    · by_cases h1 : (padicValRat p q : ZMod 2) = 1
      · rw [if_pos ⟨hpS, h1⟩, Nat.cast_one]
        have hodd : Odd (padicValRat p q) := by
          rw [← Int.not_even_iff_odd]; intro ⟨k, hk⟩
          have h0 : (padicValRat p q : ZMod 2) = 0 := by
            rw [hk, Int.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
          rw [h0] at h1; exact zero_ne_one h1
        obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
      · rw [if_neg (fun h => h1 h.2), Nat.cast_zero, sub_zero]
        have h0 : (padicValRat p q : ZMod 2) = 0 := (zmod2_eq_zero_or_one _).resolve_right h1
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        obtain ⟨k, hk⟩ := h0; exact ⟨k, by omega⟩
    · rw [if_neg (fun h => hpS h.1), Nat.cast_zero, sub_zero]; exact heven p hp hpS
  set a : ℕ := r.num.natAbs
  set b : ℕ := r.den
  have ha_pos : 0 < a := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr_pos.ne')
  have hb_pos : 0 < b := r.den_pos
  have hr_eq : r = (a : ℚ) / (b : ℚ) := by
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
    have hnum : r.num = (a : ℤ) := (Int.natAbs_of_nonneg hnum_pos.le).symm
    have hqnum : (r.num : ℚ) = (a : ℚ) := by rw [hnum, Int.cast_natCast]
    rw [← hqnum, Rat.num_div_den]
  have hcop : Nat.Coprime a b := r.reduced
  have hnat_sq : ∀ {m : ℕ}, m ≠ 0 → (∀ p : ℕ, p.Prime → Even (m.factorization p)) → ∃ k : ℕ, m = k ^ 2 :=
    fun {m} hm hfev => by
      refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
      rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_mul]
      obtain ⟨k, hk⟩ := hfev p (Nat.prime_of_mem_primeFactors hp)
      congr 1; omega
  have hfa : ∀ p : ℕ, p.Prime → Even (a.factorization p) := fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def a hp]
    by_cases hpa : p ∣ a
    · have hpb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
      have hv := hre p hp
      rw [hr_eq, padicValRat.div (Nat.cast_ne_zero.mpr ha_pos.ne') (Nat.cast_ne_zero.mpr hb_pos.ne'),
        ← padicValRat_of_nat, ← padicValRat_of_nat, padicValNat.eq_zero_of_not_dvd hpb, Nat.cast_zero, sub_zero] at hv
      obtain ⟨k, hk⟩ := hv; exact ⟨k.toNat, by omega⟩
    · rw [padicValNat.eq_zero_of_not_dvd hpa]; exact ⟨0, rfl⟩
  have hfb : ∀ p : ℕ, p.Prime → Even (b.factorization p) := fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def b hp]
    by_cases hpb : p ∣ b
    · have hpa : ¬ p ∣ a := fun hpa => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
      have hv := hre p hp
      rw [hr_eq, padicValRat.div (Nat.cast_ne_zero.mpr ha_pos.ne') (Nat.cast_ne_zero.mpr hb_pos.ne'),
        ← padicValRat_of_nat, ← padicValRat_of_nat, padicValNat.eq_zero_of_not_dvd hpa, Nat.cast_zero, zero_sub,
        even_neg] at hv
      obtain ⟨k, hk⟩ := hv; exact ⟨k.toNat, by omega⟩
    · rw [padicValNat.eq_zero_of_not_dvd hpb]; exact ⟨0, rfl⟩
  obtain ⟨ka, hka⟩ := hnat_sq ha_pos.ne' hfa
  obtain ⟨kb, hkb⟩ := hnat_sq hb_pos.ne' hfb
  have hka0 : (ka : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => ha_pos.ne' (by rw [hka, h0]; norm_num)
  have hkb0 : (kb : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => hb_pos.ne' (by rw [hkb, h0]; norm_num)
  refine ⟨Units.mk0 ((ka : ℚ) / (kb : ℚ)) (div_ne_zero hka0 hkb0), ?_⟩
  rw [← hD_cast, Units.val_mk0, div_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← hka, ← hkb, ← hr_eq]
  exact (mul_div_cancel₀ q hD_qpos.ne').symm

end LocalMonsky

/- Section 6: Normalization coboundaries, injection into Monsky kernel, and main theorem -/

section MainTheorem

open NumberField IsDedekindDomain ContinuousCohomology WeierstrassCurve.Affine

noncomputable def pointToX0 {K : Type} [Field K] (E : Affine K) (Q : E.galoisRepresentation) :
    (homogeneousCochains E.galoisRepresentation).X 0 :=
  ⟨⟨fun σ => E.galoisRepresentation.ρ σ Q, cont_orbit E Q⟩, fun g => by
    ext σ; change E.galoisRepresentation.ρ g (E.galoisRepresentation.ρ (g⁻¹ * σ) Q) = _
    rw [← show E.galoisRepresentation.ρ (g * (g⁻¹ * σ)) Q =
      E.galoisRepresentation.ρ g (E.galoisRepresentation.ρ (g⁻¹ * σ) Q) by rw [map_mul]; rfl, mul_inv_cancel_left]
    rfl⟩

lemma coboundary_norm_pair {K : Type} [Field K] [CharZero K] {n : ℕ} (hn : n ≠ 0) :
    let E := modelF K n
    let X := E.galoisRepresentation
    let φ := (homogeneousCochains X).toCycles 0 1
    let eval1 (z : cocycles X 1) (σ : Gal K) : X := (((homogeneousCochains X).iCycles 1).hom z).1 1 σ
    (∃ (b₀ : (homogeneousCochains X).X 0) (t₁ t₂ : (AC K)ˣ),
      (2 : ℕ) • φ.hom b₀ = 0 ∧
      (t₁ : AC K) ^ 2 = algebraMap K (AC K) (-1 : K) ∧
      (t₂ : AC K) ^ 2 = algebraMap K (AC K) (-(n : K)) ∧
      (∀ σ : Gal K, σ.toAlgHom (t₁ : AC K) = ((χ₁ (eval1 (φ.hom b₀) σ) : ℤ) : AC K) * (t₁ : AC K)) ∧
      (∀ σ : Gal K, σ.toAlgHom (t₂ : AC K) = ((χ₂ n (eval1 (φ.hom b₀) σ) : ℤ) : AC K) * (t₂ : AC K))) ∧
    (∃ (bn : (homogeneousCochains X).X 0) (t₁ t₂ : (AC K)ˣ),
      (2 : ℕ) • φ.hom bn = 0 ∧
      (t₁ : AC K) ^ 2 = algebraMap K (AC K) (n : K) ∧
      (t₂ : AC K) ^ 2 = algebraMap K (AC K) (2 : K) ∧
      (∀ σ : Gal K, σ.toAlgHom (t₁ : AC K) = ((χ₁ (eval1 (φ.hom bn) σ) : ℤ) : AC K) * (t₁ : AC K)) ∧
      (∀ σ : Gal K, σ.toAlgHom (t₂ : AC K) = ((χ₂ n (eval1 (φ.hom bn) σ) : ℤ) : AC K) * (t₂ : AC K))) := by
  intro E X φ eval1
  have hnC : (n : AC K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hE_K : E⁄(AC K) = modelF (AC K) n := by ext <;> simp [E, modelF]
  let eqP : X ≃+ (modelF (AC K) n).Point := eqPointEquiv hE_K
  have hχ₁_eq : ∀ P : X, χ₁ (eqP P) = χ₁ P := fun P => χ₁_eqPointEquiv hE_K P
  have hχ₂_eq : ∀ P : X, χ₂ n (eqP P) = χ₂ n P := fun P => χ₂_eqPointEquiv hE_K n P
  obtain ⟨_, _, hinj⟩ := homology1_api X
  have hρ_some : ∀ (σ : Gal K) (x y : AC K) (h : (modelF (AC K) n).Nonsingular x y),
      eqP (X.ρ σ (eqP.symm (Point.some x y h))) =
        Point.some (σ.toAlgHom x) (σ.toAlgHom y)
          ((modelF_ns hn _ _).mpr (by
            have := (modelF_ns hn x y).mp h
            simpa [map_pow, map_sub, map_mul] using congrArg σ.toAlgHom this)) := fun σ x y h => by
    change eqPointEquiv hE_K (Point.map σ.toAlgHom ((eqPointEquiv hE_K).symm (Point.some x y h))) = _
    rw [eqPointEquiv_symm_some hE_K x y h, Point.map_some, eqPointEquiv_some hE_K]
  have hbuild : ∀ (a : AC K) (ha : (modelF (AC K) n).Nonsingular a 0) (hfix : ∀ σ : Gal K, σ.toAlgHom a = a),
      ∃ (b : (homogeneousCochains X).X 0) (xQ yQ : AC K) (hQ : (modelF (AC K) n).Nonsingular xQ yQ),
        (2 : ℕ) • φ.hom b = 0 ∧
        r0 n xQ yQ ^ 2 = a ∧ rn n xQ yQ ^ 2 = a - (n : AC K) ∧ rmn n xQ yQ ^ 2 = a + (n : AC K) ∧
        (∀ σ : Gal K,
          σ.toAlgHom (r0 n xQ yQ) = ((χ₁ (eval1 (φ.hom b) σ) : ℤ) : AC K) * r0 n xQ yQ ∧
          σ.toAlgHom (rn n xQ yQ) = ((χ₂ n (eval1 (φ.hom b) σ) : ℤ) : AC K) * rn n xQ yQ ∧
          σ.toAlgHom (rmn n xQ yQ) = (((χ₁ (eval1 (φ.hom b) σ) * χ₂ n (eval1 (φ.hom b) σ) : ℤˣ) : ℤ) : AC K) * rmn n xQ yQ) :=
    fun a ha hfix => by
      obtain ⟨Qpt, hQpt⟩ := modelF_surj_two hn (Point.some a 0 ha)
      cases Qpt with
      | zero => cases hQpt
      | some xQ yQ hQ =>
        obtain ⟨hr0, hrn, hrmn, haddT⟩ := r_identities hn hQ ha hQpt
        let Q : X := eqP.symm (Point.some xQ yQ hQ)
        let b : (homogeneousCochains X).X 0 := pointToX0 E Q
        have hb1 : b.1 1 = Q := by change X.ρ 1 Q = Q; rw [map_one]; rfl
        have h2c : ∀ σ : Gal K, (2 : ℕ) • eval1 (φ.hom b) σ = 0 := fun σ => by
          change (2 : ℕ) • (((homogeneousCochains X).iCycles 1).hom (φ.hom b)).1 1 σ = 0
          rw [coboundary1_apply X b σ, hb1, nsmul_sub, ← map_nsmul]
          apply eqP.injective; rw [map_sub eqP, map_zero eqP]
          have h2Q : (2 : ℕ) • Q = eqP.symm (Point.some a 0 ha) := eqP.injective <| by
            rw [map_nsmul eqP, eqP.apply_symm_apply, eqP.apply_symm_apply]; exact hQpt
          rw [h2Q, hρ_some σ a 0 ha, eqP.apply_symm_apply]
          have hpt : Point.some (σ.toAlgHom a) (σ.toAlgHom 0)
              ((modelF_ns hn _ _).mpr (by
                have := (modelF_ns hn a 0).mp ha
                simpa [map_pow, map_sub, map_mul] using congrArg σ.toAlgHom this)) = Point.some a 0 ha :=
            (Point.some.injEq _ _ _ _ _ _).mpr ⟨hfix σ, map_zero _⟩
          rw [hpt, sub_self]
        have h2φ : (2 : ℕ) • φ.hom b = 0 := hinj <| by
          rw [map_nsmul, map_zero]; apply Subtype.ext; ext g₁ g₂
          have heq' : ∀ c : (homogeneousCochains X).X 1, X.ρ g₁ (c.1 1 (g₁⁻¹ * g₂)) = c.1 g₁ g₂ := fun c => by
            simpa [inv_mul_cancel] using DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c.2 g₁) g₁) g₂
          change (2 : ℕ) • (((homogeneousCochains X).iCycles 1).hom (φ.hom b)).1 g₁ g₂ = 0
          rw [← heq', ← map_nsmul]; exact (congrArg (X.ρ g₁) (h2c (g₁⁻¹ * g₂))).trans (map_zero _)
        refine ⟨b, xQ, yQ, hQ, h2φ, hr0, hrn, hrmn, fun σ => ?_⟩
        have hzσ : eqP (eval1 (φ.hom b) σ) = eqP (X.ρ σ Q) - Point.some xQ yQ hQ := by
          change eqP ((((homogeneousCochains X).iCycles 1).hom (φ.hom b)).1 1 σ) = _
          rw [coboundary1_apply X b σ, hb1, map_sub eqP, eqP.apply_symm_apply]
        have h2z0 : (2 : ℕ) • eqP (eval1 (φ.hom b) σ) = 0 := by
          rw [← map_nsmul eqP, h2c σ, map_zero eqP]
        obtain ⟨x', y', h', hsum, h1, h2, h3⟩ := haddT (eqP (eval1 (φ.hom b) σ)) h2z0
        have hρ_eq : Point.some (σ.toAlgHom xQ) (σ.toAlgHom yQ)
            ((modelF_ns hn _ _).mpr (by
              have := (modelF_ns hn xQ yQ).mp hQ
              simpa [map_pow, map_sub, map_mul] using congrArg σ.toAlgHom this)) = Point.some x' y' h' := by
          rw [← hρ_some σ xQ yQ hQ]
          exact (eq_add_of_sub_eq' hzσ.symm).trans hsum
        obtain ⟨hx', hy'⟩ := (Point.some.injEq _ _ _ _ _ _).mp hρ_eq
        rw [hχ₁_eq] at h1 h3; rw [hχ₂_eq] at h2 h3
        refine ⟨?_, ?_, ?_⟩
        · rw [← h1, ← hx', ← hy']; simp [r0, map_div₀, map_add, map_pow, map_mul, map_natCast, map_ofNat]
        · rw [← h2, ← hx', ← hy']; simp [rn, map_div₀, map_sub, map_pow, map_mul, map_natCast, map_ofNat]
        · rw [← h3, ← hx', ← hy']; simp [rmn, map_div₀, map_sub, map_add, map_pow, map_mul, map_natCast, map_ofNat]
  constructor
  · obtain ⟨b₀, xQ, yQ, _, h2φ, _, hrn, hrmn, hσ⟩ :=
      hbuild 0 ((modelF_ns hn 0 0).mpr (by ring)) (fun σ => map_zero _)
    have hrn0 : rn n xQ yQ ≠ 0 := fun h0 => hnC (by rw [h0, zero_pow two_ne_zero] at hrn; linear_combination hrn)
    have hrmn0 : rmn n xQ yQ ≠ 0 := fun h0 => hnC (by rw [h0, zero_pow two_ne_zero] at hrmn; linear_combination -hrmn)
    refine ⟨b₀, Units.mk0 (rmn n xQ yQ / rn n xQ yQ) (div_ne_zero hrmn0 hrn0), Units.mk0 (rn n xQ yQ) hrn0,
      h2φ, ?_, ?_, fun σ => ?_, fun σ => (hσ σ).2.1⟩
    · simp only [Units.val_mk0, div_pow, hrn, hrmn, zero_sub, zero_add, map_neg, map_one]; field_simp [hnC]
    · simp only [Units.val_mk0, hrn, zero_sub, map_neg, map_natCast]
    · simp only [Units.val_mk0, map_div₀, (hσ σ).2.1, (hσ σ).2.2, Units.val_mul, Int.cast_mul]
      have hc2 : (((χ₂ n (eval1 (φ.hom b₀) σ) : ℤ) : AC K)) ≠ 0 := by
        exact_mod_cast Units.ne_zero (χ₂ n (eval1 (φ.hom b₀) σ))
      field_simp [hrn0, hc2]
  · obtain ⟨bn, xQ, yQ, _, h2φ, hr0, _, hrmn, hσ⟩ :=
      hbuild (n : AC K) ((modelF_ns hn (n : AC K) 0).mpr (by ring)) (fun σ => map_natCast _ _)
    have hr0_ne : r0 n xQ yQ ≠ 0 := fun h0 => hnC (by rw [h0, zero_pow two_ne_zero] at hr0; exact hr0.symm)
    have hrmn_ne : rmn n xQ yQ ≠ 0 := fun h0 =>
      mul_ne_zero (two_ne_zero : (2 : AC K) ≠ 0) hnC (by rw [h0, zero_pow two_ne_zero] at hrmn; linear_combination -hrmn)
    refine ⟨bn, Units.mk0 (r0 n xQ yQ) hr0_ne, Units.mk0 (rmn n xQ yQ / r0 n xQ yQ) (div_ne_zero hrmn_ne hr0_ne),
      h2φ, ?_, ?_, fun σ => (hσ σ).1, fun σ => ?_⟩
    · simp only [Units.val_mk0, hr0, map_natCast]
    · simp only [Units.val_mk0, div_pow, hr0, hrmn, map_ofNat]; field_simp [hnC]; ring
    · simp only [Units.val_mk0, map_div₀, (hσ σ).1, (hσ σ).2.2, Units.val_mul, Int.cast_mul]
      have hc1 : (((χ₁ (eval1 (φ.hom bn) σ) : ℤ) : AC K)) ≠ 0 := by
        exact_mod_cast Units.ne_zero (χ₁ (eval1 (φ.hom bn) σ))
      field_simp [hr0_ne, hc1]

lemma local_coboundary_of_res_zero {K L : Type} [Field K] [Field L] [Algebra K L]
    (E : Affine K) (z : cocycles E.galoisRepresentation 1)
    (h0 : (ContinuousCohomology.map (gMap (algebraMap K L)) (𝟙 _) 1).hom
      ((π E.galoisRepresentation 1).hom z) = 0) :
    ∃ Q : E.galoisRepresentation, ∀ τ : Gal L,
      (((homogeneousCochains E.galoisRepresentation).iCycles 1).hom z).1 1 (gMap (algebraMap K L) τ) =
        E.galoisRepresentation.ρ (gMap (algebraMap K L) τ) Q - Q := by
  let X := E.galoisRepresentation
  let φv := gMap (algebraMap K L)
  let Xv := TopRep.res (φv : Gal L →* Gal K) X
  have hresπ : (π Xv 1).hom ((cocyclesMap φv (𝟙 Xv) 1).hom z) = 0 := by
    have hnat := congr_hom (π_map φv (𝟙 Xv) 1) z; simp only [ConcreteCategory.comp_apply] at hnat
    rw [← hnat]; exact h0
  obtain ⟨fv, hfv⟩ := (homology1_api Xv).2.1 _ |>.mp hresπ
  refine ⟨fv.1 1, fun τ => ?_⟩
  have hpt := congrArg (fun c : cocycles Xv 1 => (((homogeneousCochains Xv).iCycles 1).hom c).1 1 τ) hfv
  rw [coboundary1_apply Xv fv τ] at hpt
  have hcomm := congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φv (𝟙 Xv)) 1) z
  simp only [ConcreteCategory.comp_apply] at hcomm
  have hres := congrArg (fun c : (homogeneousCochains Xv).X 1 => c.1 1 τ) hcomm
  have hres2 : (((cochainsMap φv (𝟙 Xv)).f 1).hom (((homogeneousCochains X).iCycles 1).hom z)).1 1 τ =
      (((homogeneousCochains X).iCycles 1).hom z).1 1 (φv τ) := by
    change (((homogeneousCochains X).iCycles 1).hom z).1 (φv 1) (φv τ) = _; rw [map_one]
  exact (hpt.trans (hres.trans hres2)).symm

structure NormWitness {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ) (S : Finset ℕ)
    (x : {a : (modelF K (∏ p ∈ S, p)).tateShafarevich // (2 : ℕ) • a = 0}) where
  z : cocycles (modelF K (∏ p ∈ S, p)).galoisRepresentation 1
  d₁ : Kˣ
  d₂ : Kˣ
  s₁ : (AC K)ˣ
  s₂ : (AC K)ˣ
  c₁ : ℚˣ
  c₂ : ℚˣ
  w : {w : (S → ZMod 2) × (S → ZMod 2) //
    ∀ p : S, let ext (u : S → ZMod 2) (i : ℕ) := if h : i ∈ S then u ⟨i, h⟩ else 0
             let row (r : ℕ → ZMod 2) (q : ℕ) := ∑ l ∈ S, if jacobiSym (l : ℤ) q = -1 then r q + r l else 0
             w.2 p = row (ext w.1) p ∧ w.1 p = row (ext w.2) p + w.2 p}
  hπ : (π (modelF K (∏ p ∈ S, p)).galoisRepresentation 1).hom z = x.1.1
  h2 : (2 : ℕ) • z = 0
  hs₁_sq : (s₁ : AC K) ^ 2 = algebraMap K (AC K) (d₁ : K)
  hs₂_sq : (s₂ : AC K) ^ 2 = algebraMap K (AC K) (d₂ : K)
  hs₁_act : ∀ σ : Gal K, σ.toAlgHom (s₁ : AC K) =
    ((χ₁ ((((homogeneousCochains (modelF K (∏ p ∈ S, p)).galoisRepresentation).iCycles 1).hom z).1 1 σ) : ℤ) : AC K) * (s₁ : AC K)
  hs₂_act : ∀ σ : Gal K, σ.toAlgHom (s₂ : AC K) =
    ((χ₂ (∏ p ∈ S, p) ((((homogeneousCochains (modelF K (∏ p ∈ S, p)).galoisRepresentation).iCycles 1).hom z).1 1 σ) : ℤ) : AC K) * (s₂ : AC K)
  hd₁ : e (d₁ : K) = (∏ q ∈ S, if (if h : q ∈ S then w.1.1 ⟨q, h⟩ else 0) = 1 then (q : ℚ) else 1) * (c₁ : ℚ) ^ 2
  hd₂ : e (d₂ : K) = (∏ q ∈ S, if (if h : q ∈ S then w.1.2 ⟨q, h⟩ else 0) = 1 then (q : ℚ) else 1) * (c₂ : ℚ) ^ 2

lemma lift_norm_cocycle {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p % 8 = 3)
    (x : {a : (modelF K (∏ p ∈ S, p)).tateShafarevich // (2 : ℕ) • a = 0}) :
    let n := ∏ p ∈ S, p
    let X := (modelF K n).galoisRepresentation
    let eval1 (z : cocycles X 1) (σ : Gal K) : X := (((homogeneousCochains X).iCycles 1).hom z).1 1 σ
    ∃ (z : cocycles X 1) (d₁ d₂ : Kˣ) (s₁ s₂ : (AC K)ˣ),
      (π X 1).hom z = x.1.1 ∧ (2 : ℕ) • z = 0 ∧
      (s₁ : AC K) ^ 2 = algebraMap K (AC K) (d₁ : K) ∧
      (s₂ : AC K) ^ 2 = algebraMap K (AC K) (d₂ : K) ∧
      (∀ σ : Gal K, σ.toAlgHom (s₁ : AC K) = ((χ₁ (eval1 z σ) : ℤ) : AC K) * (s₁ : AC K)) ∧
      (∀ σ : Gal K, σ.toAlgHom (s₂ : AC K) = ((χ₂ n (eval1 z σ) : ℤ) : AC K) * (s₂ : AC K)) ∧
      0 < e (d₁ : K) ∧ Even (padicValRat 2 (e (d₂ : K))) := by
  intro n X eval1
  have hn_pos : 0 < n := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have hn : n ≠ 0 := hn_pos.ne'
  have hodd : Odd n := by
    refine Nat.odd_iff.mpr ?_
    have h2ndvd : ¬ 2 ∣ n := by
      intro hdvd; rw [Nat.prime_two.prime.dvd_finsetProd_iff] at hdvd
      obtain ⟨p, hp, h2p⟩ := hdvd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp h2p
      have := (hS p hp).2; omega
    omega
  let E := modelF K n; let HC := homogeneousCochains X; let φ := HC.toCycles 0 1
  obtain ⟨hsurj, hker, _⟩ := homology1_api X
  have hE_K : E⁄(AC K) = modelF (AC K) n := by ext <;> simp [E, modelF]
  let eqP : X ≃+ (modelF (AC K) n).Point := eqPointEquiv hE_K
  have hχ₁_eq : ∀ P : X, χ₁ (eqP P) = χ₁ P := fun P => χ₁_eqPointEquiv hE_K P
  have hχ₂_eq : ∀ P : X, χ₂ n (eqP P) = χ₂ n P := fun P => χ₂_eqPointEquiv hE_K n P
  have hχ₁_0 : χ₁ (0 : X) = 1 := rfl
  have hχ₂_0 : χ₂ n (0 : X) = 1 := rfl
  have heval2 : ∀ (z : cocycles X 1), (2 : ℕ) • z = 0 → ∀ σ : Gal K, (2 : ℕ) • eval1 z σ = 0 := fun z hz σ => by
    have h := congrArg (fun c : cocycles X 1 => ((HC.iCycles 1).hom c).1 1 σ) hz
    rw [map_nsmul, map_zero] at h; exact h
  have heval_add : ∀ (a b : cocycles X 1) (σ : Gal K), eval1 (a + b) σ = eval1 a σ + eval1 b σ := fun a b σ => by
    change (((HC.iCycles 1).hom (a + b)).1 1) σ = _; rw [map_add]; rfl
  have heval_zero : ∀ σ : Gal K, eval1 0 σ = 0 := fun σ => by
    change (((HC.iCycles 1).hom 0).1 1) σ = 0; rw [map_zero]; rfl
  obtain ⟨⟨b₀, t₀₁, t₀₂, h2b₀, ht₀₁_sq, ht₀₂_sq, ht₀₁_act, ht₀₂_act⟩,
    ⟨bn, tn₁, tn₂, h2bn, htn₁_sq, htn₂_sq, htn₁_act, htn₂_act⟩⟩ := coboundary_norm_pair (K := K) hn
  obtain ⟨z_raw, hz_raw⟩ := hsurj x.1.1
  obtain ⟨b, hb⟩ := (hker ((2 : ℕ) • z_raw)).mp (by rw [map_nsmul, hz_raw]; exact congrArg Subtype.val x.2)
  obtain ⟨Qpt, hQpt⟩ := modelF_surj_two hn (eqP (b.1 1))
  let Q : X := eqP.symm Qpt
  have hQ : (2 : ℕ) • Q = b.1 1 := eqP.injective <| by rw [map_nsmul eqP, eqP.apply_symm_apply]; exact hQpt
  let bQ : HC.X 0 := pointToX0 E Q
  have hbQ : (2 : ℕ) • bQ = b := by
    apply Subtype.ext; ext σ
    have hbσ : X.ρ σ (b.1 (σ⁻¹ * σ)) = b.1 σ := DFunLike.congr_fun (b.2 σ) σ
    rw [inv_mul_cancel] at hbσ; change (2 : ℕ) • X.ρ σ Q = b.1 σ; rw [← map_nsmul, hQ, hbσ]
  have hπQ : (π X 1).hom (φ.hom bQ) = 0 := congr_hom (HC.toCycles_comp_homologyπ 0 1) bQ
  let z₀ : cocycles X 1 := z_raw - φ.hom bQ
  have hz₀_π : (π X 1).hom z₀ = x.1.1 := by rw [map_sub, hz_raw, hπQ, sub_zero]
  have hz₀_2 : (2 : ℕ) • z₀ = 0 := by rw [smul_sub, ← map_nsmul, hbQ, hb, sub_self]
  have hρ_some : ∀ (σ : Gal K) (a y : AC K) (h : (modelF (AC K) n).Nonsingular a y),
      eqP (X.ρ σ (eqP.symm (Point.some a y h))) =
        Point.some (σ.toAlgHom a) (σ.toAlgHom y)
          ((modelF_ns hn _ _).mpr (by
            have := (modelF_ns hn a y).mp h
            simpa [map_pow, map_sub, map_mul] using congrArg σ.toAlgHom this)) := fun σ a y h => by
    change eqPointEquiv hE_K (Point.map σ.toAlgHom ((eqPointEquiv hE_K).symm (Point.some a y h))) = _
    rw [eqPointEquiv_symm_some hE_K a y h, Point.map_some, eqPointEquiv_some hE_K]
  have hz₀_mul : ∀ σ τ : Gal K, eval1 z₀ (σ * τ) = eval1 z₀ σ + eval1 z₀ τ := fun σ τ => by
    have hm : eval1 z₀ (σ * τ) = eval1 z₀ σ + X.ρ σ (eval1 z₀ τ) := cocycle1_apply_mul X z₀ σ τ
    have hfix2 : ∀ P : X, (2 : ℕ) • P = 0 → X.ρ σ P = P := fun P hP => by
      apply eqP.injective
      have hP' : (2 : ℕ) • eqP P = 0 := by rw [← map_nsmul eqP, hP, map_zero eqP]
      rcases modelF_two_torsion hn (eqP P) hP' with h0 | ⟨h, h0⟩ | ⟨h, h0⟩ | ⟨h, h0⟩
      · have : P = 0 := eqP.injective (h0.trans (map_zero eqP).symm); rw [this, map_zero]
      · have hPe : P = eqP.symm (Point.some 0 0 h) := eqP.injective (h0.trans (eqP.apply_symm_apply _).symm)
        rw [hPe, hρ_some σ 0 0 h, eqP.apply_symm_apply]
        exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨map_zero _, map_zero _⟩
      · have hPe : P = eqP.symm (Point.some (n : AC K) 0 h) := eqP.injective (h0.trans (eqP.apply_symm_apply _).symm)
        rw [hPe, hρ_some σ (n : AC K) 0 h, eqP.apply_symm_apply]
        exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨map_natCast _ _, map_zero _⟩
      · have hPe : P = eqP.symm (Point.some (-(n : AC K)) 0 h) := eqP.injective (h0.trans (eqP.apply_symm_apply _).symm)
        rw [hPe, hρ_some σ (-(n : AC K)) 0 h, eqP.apply_symm_apply]
        exact (Point.some.injEq _ _ _ _ _ _).mpr ⟨by simp, map_zero _⟩
    rw [hm, hfix2 (eval1 z₀ τ) (heval2 z₀ hz₀_2 τ)]
  have hz₀_one : eval1 z₀ 1 = 0 := by
    have h := hz₀_mul 1 1; rw [mul_one] at h; exact left_eq_add.mp h
  have hcont : Continuous (eval1 z₀) := (((HC.iCycles 1).hom z₀).1 1).continuous
  have hopen0 : IsOpen {σ : Gal K | eval1 z₀ σ = 0} := by
    let : DiscreteTopology X := ⟨X.hV3.ext_iff.mpr fun _ => Iff.rfl⟩
    exact isOpen_discrete ({0} : Set X) |>.preimage hcont
  let ψ₁ : Gal K →* ℤˣ :=
    { toFun := fun σ => χ₁ (eval1 z₀ σ)
      map_one' := by rw [hz₀_one]; exact hχ₁_0
      map_mul' := fun σ τ => by
        rw [hz₀_mul σ τ, ← hχ₁_eq, ← hχ₁_eq, ← hχ₁_eq, map_add eqP]
        exact χ₁_add hn (by rw [← map_nsmul eqP, heval2 z₀ hz₀_2 σ, map_zero eqP])
          (by rw [← map_nsmul eqP, heval2 z₀ hz₀_2 τ, map_zero eqP]) }
  let ψ₂ : Gal K →* ℤˣ :=
    { toFun := fun σ => χ₂ n (eval1 z₀ σ)
      map_one' := by rw [hz₀_one]; exact hχ₂_0
      map_mul' := fun σ τ => by
        rw [hz₀_mul σ τ, ← hχ₂_eq, ← hχ₂_eq, ← hχ₂_eq, map_add eqP]
        exact χ₂_add hn (by rw [← map_nsmul eqP, heval2 z₀ hz₀_2 σ, map_zero eqP])
          (by rw [← map_nsmul eqP, heval2 z₀ hz₀_2 τ, map_zero eqP]) }
  have hψ_open : ∀ (ψ : Gal K →* ℤˣ), (∀ σ, eval1 z₀ σ = 0 → ψ σ = 1) → IsOpen {σ : Gal K | ψ σ = 1} :=
    fun ψ h1 => by
      rw [isOpen_iff_mem_nhds]; intro σ hσ
      refine Filter.mem_of_superset ((hopen0.leftCoset σ).mem_nhds ⟨1, hz₀_one, mul_one σ⟩) ?_
      rintro τ ⟨g, hg, rfl⟩; change ψ (σ * g) = 1; rw [map_mul, hσ, h1 g hg, mul_one]
  obtain ⟨d₁₀, s₁₀, hs₁₀_sq, hs₁₀_act⟩ := quadratic_kummer K ψ₁ (hψ_open ψ₁ fun σ h => by simp [ψ₁, h, hχ₁_0])
  obtain ⟨d₂₀, s₂₀, hs₂₀_sq, hs₂₀_act⟩ := quadratic_kummer K ψ₂ (hψ_open ψ₂ fun σ h => by simp [ψ₂, h, hχ₂_0])
  let ε₁ : Bool := decide (e (d₁₀ : K) < 0)
  let ε₂ : Bool := decide (¬ Even (padicValRat 2 (e (d₂₀ : K))))
  let z₁ : cocycles X 1 := if ε₁ then φ.hom b₀ else 0
  let z₂ : cocycles X 1 := if ε₂ then φ.hom bn else 0
  let z : cocycles X 1 := z₀ + z₁ + z₂
  have hz_π : (π X 1).hom z = x.1.1 := by
    have h1 : (π X 1).hom z₁ = 0 := by
      dsimp only [z₁]; split_ifs
      · exact congr_hom (HC.toCycles_comp_homologyπ 0 1) b₀
      · exact map_zero _
    have h2 : (π X 1).hom z₂ = 0 := by
      dsimp only [z₂]; split_ifs
      · exact congr_hom (HC.toCycles_comp_homologyπ 0 1) bn
      · exact map_zero _
    rw [map_add, map_add, hz₀_π, h1, h2, add_zero, add_zero]
  have hz1_2 : (2 : ℕ) • z₁ = 0 := by
    dsimp only [z₁]; split_ifs
    · exact h2b₀
    · exact smul_zero 2
  have hz2_2 : (2 : ℕ) • z₂ = 0 := by
    dsimp only [z₂]; split_ifs
    · exact h2bn
    · exact smul_zero 2
  have hz_2 : (2 : ℕ) • z = 0 := by rw [smul_add, smul_add, hz₀_2, hz1_2, hz2_2, add_zero, add_zero]
  let u₁ : Kˣ := if ε₁ then -1 else 1
  let u₂ : Kˣ := if ε₁ then Units.mk0 (-(n : K)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)) else 1
  let v₁ : Kˣ := if ε₂ then Units.mk0 (n : K) (Nat.cast_ne_zero.mpr hn) else 1
  let v₂ : Kˣ := if ε₂ then Units.mk0 (2 : K) two_ne_zero else 1
  let s₁ : (AC K)ˣ := s₁₀ * (if ε₁ then t₀₁ else 1) * (if ε₂ then tn₁ else 1)
  let s₂ : (AC K)ˣ := s₂₀ * (if ε₁ then t₀₂ else 1) * (if ε₂ then tn₂ else 1)
  let d₁ : Kˣ := d₁₀ * u₁ * v₁
  let d₂ : Kˣ := d₂₀ * u₂ * v₂
  have hs₁_sq : (s₁ : AC K) ^ 2 = algebraMap K (AC K) (d₁ : K) := by
    simp only [s₁, d₁, u₁, v₁, Units.val_mul, mul_pow, map_mul, hs₁₀_sq]
    congr 1; congr 1
    · cases ε₁ <;> simp [ht₀₁_sq]
    · cases ε₂ <;> simp [htn₁_sq]
  have hs₂_sq : (s₂ : AC K) ^ 2 = algebraMap K (AC K) (d₂ : K) := by
    simp only [s₂, d₂, u₂, v₂, Units.val_mul, mul_pow, map_mul, hs₂₀_sq]
    congr 1; congr 1
    · cases ε₁ <;> simp [ht₀₂_sq]
    · cases ε₂ <;> simp [htn₂_sq]
  have hχ₁_z : ∀ σ, χ₁ (eval1 z σ) = χ₁ (eval1 z₀ σ) * χ₁ (eval1 z₁ σ) * χ₁ (eval1 z₂ σ) := fun σ => by
    rw [heval_add, heval_add, ← hχ₁_eq, map_add eqP, map_add eqP,
      χ₁_add hn (by rw [← map_add eqP, ← map_nsmul eqP, ← heval_add, heval2 _ (by rw [smul_add, hz₀_2, hz1_2, add_zero]) σ, map_zero eqP])
        (by rw [← map_nsmul eqP, heval2 _ hz2_2 σ, map_zero eqP]),
      χ₁_add hn (by rw [← map_nsmul eqP, heval2 _ hz₀_2 σ, map_zero eqP])
        (by rw [← map_nsmul eqP, heval2 _ hz1_2 σ, map_zero eqP]),
      hχ₁_eq, hχ₁_eq, hχ₁_eq]
  have hχ₂_z : ∀ σ, χ₂ n (eval1 z σ) = χ₂ n (eval1 z₀ σ) * χ₂ n (eval1 z₁ σ) * χ₂ n (eval1 z₂ σ) := fun σ => by
    rw [heval_add, heval_add, ← hχ₂_eq, map_add eqP, map_add eqP,
      χ₂_add hn (by rw [← map_add eqP, ← map_nsmul eqP, ← heval_add, heval2 _ (by rw [smul_add, hz₀_2, hz1_2, add_zero]) σ, map_zero eqP])
        (by rw [← map_nsmul eqP, heval2 _ hz2_2 σ, map_zero eqP]),
      χ₂_add hn (by rw [← map_nsmul eqP, heval2 _ hz₀_2 σ, map_zero eqP])
        (by rw [← map_nsmul eqP, heval2 _ hz1_2 σ, map_zero eqP]),
      hχ₂_eq, hχ₂_eq, hχ₂_eq]
  have hs₁_act : ∀ σ : Gal K, σ.toAlgHom (s₁ : AC K) = ((χ₁ (eval1 z σ) : ℤ) : AC K) * (s₁ : AC K) := fun σ => by
    rw [hχ₁_z σ]; simp only [s₁, Units.val_mul, map_mul, Int.cast_mul]
    have h0 : σ.toAlgHom (s₁₀ : AC K) = ((χ₁ (eval1 z₀ σ) : ℤ) : AC K) * (s₁₀ : AC K) := hs₁₀_act σ
    have h1 : σ.toAlgHom ((if ε₁ then t₀₁ else 1 : (AC K)ˣ) : AC K) =
        ((χ₁ (eval1 z₁ σ) : ℤ) : AC K) * ((if ε₁ then t₀₁ else 1 : (AC K)ˣ) : AC K) := by
      dsimp only [z₁]; cases ε₁
      · simp [heval_zero, hχ₁_0]
      · exact ht₀₁_act σ
    have h2 : σ.toAlgHom ((if ε₂ then tn₁ else 1 : (AC K)ˣ) : AC K) =
        ((χ₁ (eval1 z₂ σ) : ℤ) : AC K) * ((if ε₂ then tn₁ else 1 : (AC K)ˣ) : AC K) := by
      dsimp only [z₂]; cases ε₂
      · simp [heval_zero, hχ₁_0]
      · exact htn₁_act σ
    rw [h0, h1, h2]; ring
  have hs₂_act : ∀ σ : Gal K, σ.toAlgHom (s₂ : AC K) = ((χ₂ n (eval1 z σ) : ℤ) : AC K) * (s₂ : AC K) := fun σ => by
    rw [hχ₂_z σ]; simp only [s₂, Units.val_mul, map_mul, Int.cast_mul]
    have h0 : σ.toAlgHom (s₂₀ : AC K) = ((χ₂ n (eval1 z₀ σ) : ℤ) : AC K) * (s₂₀ : AC K) := hs₂₀_act σ
    have h1 : σ.toAlgHom ((if ε₁ then t₀₂ else 1 : (AC K)ˣ) : AC K) =
        ((χ₂ n (eval1 z₁ σ) : ℤ) : AC K) * ((if ε₁ then t₀₂ else 1 : (AC K)ˣ) : AC K) := by
      dsimp only [z₁]; cases ε₁
      · simp [heval_zero, hχ₂_0]
      · exact ht₀₂_act σ
    have h2 : σ.toAlgHom ((if ε₂ then tn₂ else 1 : (AC K)ˣ) : AC K) =
        ((χ₂ n (eval1 z₂ σ) : ℤ) : AC K) * ((if ε₂ then tn₂ else 1 : (AC K)ˣ) : AC K) := by
      dsimp only [z₂]; cases ε₂
      · simp [heval_zero, hχ₂_0]
      · exact htn₂_act σ
    rw [h0, h1, h2]; ring
  have hd₁_pos : 0 < e (d₁ : K) := by
    have hne0 : e (d₁₀ : K) ≠ 0 := (map_ne_zero_iff e e.injective).mpr d₁₀.ne_zero
    have hv1_pos : (0 : ℚ) < e (v₁ : K) := by
      dsimp only [v₁]; cases ε₂ <;> simp [Nat.cast_pos.mpr hn_pos]
    have hu1_pos : (0 : ℚ) < e (d₁₀ : K) * e (u₁ : K) := by
      dsimp only [u₁, ε₁]; by_cases hlt : e (d₁₀ : K) < 0
      · simp [hlt]
      · simp [hlt]; exact lt_of_le_of_ne (not_lt.mp hlt) hne0.symm
    simpa only [d₁, Units.val_mul, map_mul] using mul_pos hu1_pos hv1_pos
  have hd₂_v2 : Even (padicValRat 2 (e (d₂ : K))) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hd20_ne : e (d₂₀ : K) ≠ 0 := (map_ne_zero_iff e e.injective).mpr d₂₀.ne_zero
    have hu2_ne : e (u₂ : K) ≠ 0 := (map_ne_zero_iff e e.injective).mpr u₂.ne_zero
    have hv2_ne : e (v₂ : K) ≠ 0 := (map_ne_zero_iff e e.injective).mpr v₂.ne_zero
    have hu2_v2 : padicValRat 2 (e (u₂ : K)) = 0 := by
      dsimp only [u₂]; cases ε₁
      · simp
      · simp only [↓reduceIte, Units.val_mk0, map_neg, map_natCast, padicValRat.neg, ← padicValRat_of_nat]
        have h2ndvd : ¬ 2 ∣ n := Nat.odd_iff.mp hodd |> fun h => by omega
        simp [padicValNat.eq_zero_of_not_dvd h2ndvd]
    have hval : padicValRat 2 (e (d₂ : K)) = padicValRat 2 (e (d₂₀ : K)) + padicValRat 2 (e (v₂ : K)) := by
      simp only [d₂, Units.val_mul, map_mul]
      rw [padicValRat.mul (mul_ne_zero hd20_ne hu2_ne) hv2_ne, padicValRat.mul hd20_ne hu2_ne, hu2_v2, add_zero]
    rw [hval]; dsimp only [v₂, ε₂]
    by_cases hev : Even (padicValRat 2 (e (d₂₀ : K)))
    · simp [hev]
    · simp only [hev, not_false_eq_true, decide_true, ↓reduceIte, Units.val_mk0, map_ofNat]
      have h2val : padicValRat 2 (2 : ℚ) = 1 := by
        rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← padicValRat_of_nat, padicValNat_self]; rfl
      rw [h2val]; obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hev; exact ⟨k + 1, by omega⟩
  exact ⟨z, d₁, d₂, s₁, s₂, hz_π, hz_2, hs₁_sq, hs₂_sq, hs₁_act, hs₂_act, hd₁_pos, hd₂_v2⟩

lemma exists_normWitness {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p % 8 = 3)
    (x : {a : (modelF K (∏ p ∈ S, p)).tateShafarevich // (2 : ℕ) • a = 0}) :
    Nonempty (NormWitness e S x) := by
  let n : ℕ := ∏ p ∈ S, p
  let E := modelF K n; let X := E.galoisRepresentation
  let eval1 (z : cocycles X 1) (σ : Gal K) : X := (((homogeneousCochains X).iCycles 1).hom z).1 1 σ
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hn : n ≠ 0 := (Finset.prod_pos fun p hp => (hS p hp).1.pos).ne'
  have hodd : Odd n := by
    refine Nat.odd_iff.mpr ?_
    have h2ndvd : ¬ 2 ∣ n := by
      intro hdvd; rw [Nat.prime_two.prime.dvd_finsetProd_iff] at hdvd
      obtain ⟨p, hp, h2p⟩ := hdvd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).mp h2p
      have := (hS p hp).2; omega
    omega
  obtain ⟨z, d₁, d₂, s₁, s₂, hz_π, hz_2, hs₁_sq, hs₂_sq, hs₁_act, hs₂_act, hd₁_pos, hd₂_v2⟩ :=
    lift_norm_cocycle e S hS x
  have heval2 : ∀ σ : Gal K, (2 : ℕ) • eval1 z σ = 0 := fun σ => by
    have h := congrArg (fun c : cocycles X 1 => (((homogeneousCochains X).iCycles 1).hom c).1 1 σ) hz_2
    rw [map_nsmul, map_zero] at h; exact h
  have hd₁_ne : e (d₁ : K) ≠ 0 := (map_ne_zero_iff e e.injective).mpr d₁.ne_zero
  have hd₂_ne : e (d₂ : K) ≠ 0 := (map_ne_zero_iff e e.injective).mpr d₂.ne_zero
  have hloc_inf : LocalKummer ℝ (n : ℝ) (e (d₁ : K) : ℝ) (e (d₂ : K) : ℝ) := by
    have : CharZero (vInf e).Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
    have hres0 := (mem_tateShafarevich _ _ _ _).mp x.1.2.1 (vInf e)
    rw [← hz_π] at hres0
    obtain ⟨Qinf, hQinf⟩ := local_coboundary_of_res_zero E z hres0
    have hlk := local_kummer_class (algebraMap K (vInf e).Completion) hn (eval1 z) heval2
      d₁ d₂ s₁ s₂ hs₁_sq hs₂_sq hs₁_act hs₂_act Qinf hQinf
    have hmap := LocalKummer.map (InfinitePlace.Completion.extensionEmbeddingOfIsReal (vInf_isReal e)) hlk
    rwa [embInf_algebraMap e (d₁ : K), embInf_algebraMap e (d₂ : K)] at hmap
  have hd₂_pos : 0 < e (d₂ : K) :=
    Rat.cast_pos.mp (local_inf_pos hn (Rat.cast_pos.mpr hd₁_pos) (Rat.cast_ne_zero.mpr hd₂_ne) hloc_inf)
  have hloc_fin : ∀ (p : ℕ) (hp : p.Prime),
      LocalKummer ((vFin e p hp).adicCompletion K) (n : _)
        (algebraMap K _ ((e (d₁ : K) : ℚ) : K)) (algebraMap K _ ((e (d₂ : K) : ℚ) : K)) := fun p hp => by
    have : CharZero ((vFin e p hp).adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
    have hres0 := (mem_tateShafarevich _ _ _ _).mp x.1.2.2 (vFin e p hp)
    rw [← hz_π] at hres0
    obtain ⟨Qv, hQv⟩ := local_coboundary_of_res_zero E z hres0
    have hlk := local_kummer_class (algebraMap K ((vFin e p hp).adicCompletion K)) hn (eval1 z) heval2
      d₁ d₂ s₁ s₂ hs₁_sq hs₂_sq hs₁_act hs₂_act Qv hQv
    rwa [← eq_ratCast_of_algEquiv e (d₁ : K), ← eq_ratCast_of_algEquiv e (d₂ : K)]
  have hd₁_v2 : Even (padicValRat 2 (e (d₁ : K))) :=
    local_two_even e hodd hd₁_ne (hloc_fin 2 Nat.prime_two)
  have hgood : ∀ p : ℕ, p.Prime → p ∉ S → Even (padicValRat p (e (d₁ : K))) ∧ Even (padicValRat p (e (d₂ : K))) :=
    fun p hp hpS => by
      by_cases hp2 : p = 2
      · subst hp2; exact ⟨hd₁_v2, hd₂_v2⟩
      · have hpn : ¬ p ∣ n := by
          intro hdvd; rw [hp.prime.dvd_finsetProd_iff] at hdvd
          obtain ⟨q, hqS, hpq⟩ := hdvd
          exact hpS (((Nat.prime_dvd_prime_iff_eq hp (hS q hqS).1).mp hpq) ▸ hqS)
        exact local_good_even e hp hp2 hpn hd₁_ne hd₂_ne (hloc_fin p hp)
  obtain ⟨c₁, hc₁⟩ := rat_pos_squarefree_factor S hS_prime hd₁_pos (fun p hp hpS => (hgood p hp hpS).1)
  obtain ⟨c₂, hc₂⟩ := rat_pos_squarefree_factor S hS_prime hd₂_pos (fun p hp hpS => (hgood p hp hpS).2)
  let u : S → ZMod 2 := fun p => (padicValRat p.1 (e (d₁ : K)) : ZMod 2)
  let v : S → ZMod 2 := fun p => (padicValRat p.1 (e (d₂ : K)) : ZMod 2)
  have hc₁' : e (d₁ : K) = (∏ q ∈ S, if (if h : q ∈ S then u ⟨q, h⟩ else 0) = 1 then (q : ℚ) else 1) * (c₁ : ℚ) ^ 2 := by
    rw [hc₁]; congr 1; refine Finset.prod_congr rfl fun q hq => by simp [u, hq]
  have hc₂' : e (d₂ : K) = (∏ q ∈ S, if (if h : q ∈ S then v ⟨q, h⟩ else 0) = 1 then (q : ℚ) else 1) * (c₂ : ℚ) ^ 2 := by
    rw [hc₂]; congr 1; refine Finset.prod_congr rfl fun q hq => by simp [v, hq]
  have hmonsky : ∀ p : S, let ext (w : S → ZMod 2) (i : ℕ) := if h : i ∈ S then w ⟨i, h⟩ else 0
      let row (r : ℕ → ZMod 2) (q : ℕ) := ∑ l ∈ S, if jacobiSym (l : ℤ) q = -1 then r q + r l else 0
      v p = row (ext u) p ∧ u p = row (ext v) p + v p := fun ⟨p, hpS⟩ => by
    have hlp := hloc_fin p (hS p hpS).1
    rw [hc₁', hc₂'] at hlp
    exact local_bad_monsky e S hS u v c₁ c₂ hpS hlp
  exact ⟨⟨z, d₁, d₂, s₁, s₂, c₁, c₂, ⟨(u, v), hmonsky⟩, hz_π, hz_2, hs₁_sq, hs₂_sq, hs₁_act, hs₂_act, hc₁', hc₂'⟩⟩

lemma sha2_inj_monsky {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p % 8 = 3) :
    let n := ∏ p ∈ S, p
    let E := modelF K n
    let row (x : ℕ → ZMod 2) (p : ℕ) := ∑ q ∈ S, if jacobiSym (q : ℤ) p = -1 then x p + x q else 0
    ∃ ι : {a : E.tateShafarevich // (2 : ℕ) • a = 0} →
      {w : (S → ZMod 2) × (S → ZMod 2) //
        ∀ p : S, let ext (u : S → ZMod 2) (i : ℕ) := if h : i ∈ S then u ⟨i, h⟩ else 0
                 w.2 p = row (ext w.1) p ∧ w.1 p = row (ext w.2) p + w.2 p},
      Function.Injective ι := by
  intro n E row
  have hn : n ≠ 0 := (Finset.prod_pos fun p hp => (hS p hp).1.pos).ne'
  let X := E.galoisRepresentation
  let HC := homogeneousCochains X
  let eval1 (z : cocycles X 1) (σ : Gal K) : X := ((HC.iCycles 1).hom z).1 1 σ
  obtain ⟨_, _, hinj⟩ := homology1_api X
  have hE_K : E⁄(AC K) = modelF (AC K) n := by ext <;> simp [E, modelF]
  let eqP : X ≃+ (modelF (AC K) n).Point := eqPointEquiv hE_K
  have hχ₁_eq : ∀ P : X, χ₁ (eqP P) = χ₁ P := fun P => χ₁_eqPointEquiv hE_K P
  have hχ₂_eq : ∀ P : X, χ₂ n (eqP P) = χ₂ n P := fun P => χ₂_eqPointEquiv hE_K n P
  have heval2 : ∀ (z : cocycles X 1), (2 : ℕ) • z = 0 → ∀ σ : Gal K, (2 : ℕ) • eval1 z σ = 0 := fun z hz σ => by
    have h := congrArg (fun c : cocycles X 1 => ((HC.iCycles 1).hom c).1 1 σ) hz
    rw [map_nsmul, map_zero] at h; exact h
  let W : ∀ x : {a : E.tateShafarevich // (2 : ℕ) • a = 0}, NormWitness e S x :=
    fun x => Classical.choice (exists_normWitness e S hS x)
  refine ⟨fun x => (W x).w, fun x y hxy => ?_⟩
  let wx := W x; let wy := W y
  have hχ_eq_of_ratio : ∀ (da db : Kˣ) (sa sb : (AC K)ˣ) (ca cb : ℚˣ) (D : ℚ)
      (hsa_sq : (sa : AC K) ^ 2 = algebraMap K (AC K) (da : K))
      (hsb_sq : (sb : AC K) ^ 2 = algebraMap K (AC K) (db : K))
      (hda : e (da : K) = D * (ca : ℚ) ^ 2) (hdb : e (db : K) = D * (cb : ℚ) ^ 2)
      (χa χb : Gal K → ℤˣ)
      (hsa_act : ∀ σ : Gal K, σ.toAlgHom (sa : AC K) = ((χa σ : ℤ) : AC K) * (sa : AC K))
      (hsb_act : ∀ σ : Gal K, σ.toAlgHom (sb : AC K) = ((χb σ : ℤ) : AC K) * (sb : AC K)),
      ∀ σ : Gal K, χa σ = χb σ := fun da db sa sb ca cb D hsa_sq hsb_sq hda hdb χa χb hsa_act hsb_act σ => by
    have hD0 : D ≠ 0 := fun h0 => (map_ne_zero_iff e e.injective).mpr da.ne_zero (by rw [hda, h0, zero_mul])
    have hrat : e (da : K) / e (db : K) = ((ca : ℚ) / (cb : ℚ)) ^ 2 := by
      rw [hda, hdb, div_pow]; field_simp [hD0, cb.ne_zero]
    have hKrat : (da : K) / (db : K) = (((ca : ℚ) / (cb : ℚ) : ℚ) : K) ^ 2 := by
      apply e.injective; rw [map_div₀, map_pow, algEquiv_ratCast]; exact hrat
    have hsq_eq : ((sa : AC K) / (sb : AC K)) ^ 2 = (algebraMap K (AC K) (((ca : ℚ) / (cb : ℚ) : ℚ) : K)) ^ 2 := by
      rw [div_pow, hsa_sq, hsb_sq, ← map_div₀, hKrat, map_pow]
    have hfix : σ.toAlgHom ((sa : AC K) / (sb : AC K)) = (sa : AC K) / (sb : AC K) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
      · rw [h, AlgHom.commutes]
      · rw [h, map_neg, AlgHom.commutes]
    rw [map_div₀, hsa_act σ, hsb_act σ] at hfix
    have hratio : (((χa σ : ℤ) : AC K)) = ((χb σ : ℤ) : AC K) := by
      have hsb0 : (sb : AC K) ≠ 0 := sb.ne_zero
      have hcb0 : (((χb σ : ℤ) : AC K)) ≠ 0 := by exact_mod_cast Units.ne_zero (χb σ)
      field_simp [hsb0, hcb0] at hfix
      exact hfix
    exact Units.ext (Int.cast_injective hratio)
  have hwy1 : e (wy.d₁ : K) = (∏ q ∈ S, if (if h : q ∈ S then wx.w.1.1 ⟨q, h⟩ else 0) = 1 then (q : ℚ) else 1) * (wy.c₁ : ℚ) ^ 2 := by
    rw [show wx.w = wy.w from hxy]; exact wy.hd₁
  have hwy2 : e (wy.d₂ : K) = (∏ q ∈ S, if (if h : q ∈ S then wx.w.1.2 ⟨q, h⟩ else 0) = 1 then (q : ℚ) else 1) * (wy.c₂ : ℚ) ^ 2 := by
    rw [show wx.w = wy.w from hxy]; exact wy.hd₂
  have hχ₁_eq' : ∀ σ, χ₁ (eval1 wx.z σ) = χ₁ (eval1 wy.z σ) :=
    hχ_eq_of_ratio wx.d₁ wy.d₁ wx.s₁ wy.s₁ wx.c₁ wy.c₁ _ wx.hs₁_sq wy.hs₁_sq wx.hd₁ hwy1 _ _ wx.hs₁_act wy.hs₁_act
  have hχ₂_eq' : ∀ σ, χ₂ n (eval1 wx.z σ) = χ₂ n (eval1 wy.z σ) :=
    hχ_eq_of_ratio wx.d₂ wy.d₂ wx.s₂ wy.s₂ wx.c₂ wy.c₂ _ wx.hs₂_sq wy.hs₂_sq wx.hd₂ hwy2 _ _ wx.hs₂_act wy.hs₂_act
  have heval_eq : ∀ σ, eval1 wx.z σ = eval1 wy.z σ := fun σ => eqP.injective <| by
    have h1 : (2 : ℕ) • eqP (eval1 wx.z σ) = 0 := by
      rw [← map_nsmul eqP, heval2 wx.z wx.h2 σ, map_zero eqP]
    have h2 : (2 : ℕ) • eqP (eval1 wy.z σ) = 0 := by
      rw [← map_nsmul eqP, heval2 wy.z wy.h2 σ, map_zero eqP]
    exact eq_of_χ_eq hn h1 h2
      ((hχ₁_eq _).trans ((hχ₁_eq' σ).trans (hχ₁_eq _).symm))
      ((hχ₂_eq _).trans ((hχ₂_eq' σ).trans (hχ₂_eq _).symm))
  have hci : (HC.iCycles 1).hom wx.z = (HC.iCycles 1).hom wy.z := by
    apply Subtype.ext; ext g₁ g₂
    have heq' : ∀ c : HC.X 1, X.ρ g₁ (c.1 1 (g₁⁻¹ * g₂)) = c.1 g₁ g₂ := fun c => by
      simpa [inv_mul_cancel] using DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (c.2 g₁) g₁) g₂
    rw [← heq', ← heq']; exact congrArg (X.ρ g₁) (heval_eq (g₁⁻¹ * g₂))
  exact Subtype.ext (Subtype.ext (wx.hπ.symm.trans ((congrArg (π X 1).hom (hinj hci)).trans wy.hπ)))

lemma surj_sha2_aux {K : Type} [Field K] [NumberField K] (e : K ≃ₐ[ℚ] ℚ)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3)
    (v : WeierstrassCurve.VariableChange ℚ) (E : WeierstrassCurve.Affine ℚ)
    (hE : E = v • (⟨0, 0, 0, -((∏ p ∈ S, p : ℕ) : ℚ) ^ 2, 0⟩ : WeierstrassCurve.Affine ℚ)) :
    let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
      ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
    let A := (E.baseChange K).toAffine.tateShafarevich
    ∃ f : {w : (S → ZMod 2) × (S → ZMod 2) //
      ∀ p : S, let ext (u : S → ZMod 2) (i : ℕ) := if h : i ∈ S then u ⟨i, h⟩ else 0
               w.2 p = row S (ext w.1) p ∧ w.1 p = row S (ext w.2) p + w.2 p} →
      {a : A // 2 • a = 0}, Function.Surjective f := by
  intro row A
  set n : ℕ := ∏ p ∈ S, p
  have hn : n ≠ 0 := (Finset.prod_pos fun p hp => (hS p hp).1.pos).ne'
  have : (modelF K n).IsElliptic := modelF_isElliptic hn
  have hbase_model : ((⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve.Affine ℚ).baseChange K).toAffine = modelF K n := by
    ext <;> simp [modelF]
  have hbase_E : (v.baseChange K) • modelF K n = (E.baseChange K).toAffine := by
    rw [hE, ← hbase_model]
    exact WeierstrassCurve.map_variableChange (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve.Affine ℚ) v (algebraMap ℚ K)
  obtain ⟨ι₁, hι₁⟩ := sha2_inj_of_vc (modelF K n) (E.baseChange K).toAffine (v.baseChange K) hbase_E
  obtain ⟨ι₂, hι₂⟩ := sha2_inj_monsky e S hS
  let ι := ι₂ ∘ ι₁
  have hι : Function.Injective ι := hι₂.comp hι₁
  refine ⟨fun w => if h : ∃ a : {a : A // 2 • a = 0}, ι a = w then Classical.choose h else ⟨0, smul_zero 2⟩, fun a => ?_⟩
  refine ⟨ι a, ?_⟩
  have hex : ∃ a' : {a : A // 2 • a = 0}, ι a' = ι a := ⟨a, rfl⟩
  dsimp only
  rw [dif_pos hex]
  exact hι (Classical.choose_spec hex)

theorem surj_sha2 :
    let row (S : Finset ℕ) (x : ℕ → ZMod 2) (p : ℕ) :=
      ∑ q ∈ S, if jacobiSym q p = -1 then x p + x q else 0
    let model (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(n : ℚ)^2, 0⟩
    ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ p % 8 = 3) →
    ∀ (v : WeierstrassCurve.VariableChange ℚ) (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      E = v • model (∏ p ∈ S, p) →
      let K := E.twoTorsionPolynomial.toPoly.SplittingField
      letI : NumberField K := NumberField.of_module_finite ℚ _
      let A := (E.baseChange K).toAffine.tateShafarevich
      Nonempty (K ≃ₐ[ℚ] ℚ) →
      ∃ f : {w : (S → ZMod 2) × (S → ZMod 2) //
        ∀ p : S, let ext (u : S → ZMod 2) (i : ℕ) := if h : i ∈ S then u ⟨i,h⟩ else 0
                 w.2 p = row S (ext w.1) p ∧ w.1 p = row S (ext w.2) p + w.2 p} →
        {a : A // 2 • a = 0}, Function.Surjective f := by
  intro row model S hS v E _ hE K A ⟨e⟩
  let _ : NumberField K := NumberField.of_module_finite ℚ _
  exact surj_sha2_aux e S hS v E hE

end MainTheorem

end OMA_Monsky

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2_H2_R1.H1 :=
  OMA_Monsky.surj_sha2
