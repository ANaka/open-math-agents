import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1
import Mathlib

/-!
Admissible `VariableChange ℚ` invariance of finiteness of `Sha(E/ℚ)[2]`.
-/

namespace OMA_VCSha2

open CategoryTheory ContinuousCohomology ContRepresentation TopRep WeierstrassCurve WeierstrassCurve.Affine
open ConcreteCategory (congr_hom)
open Units (val_inv_eq_inv_val)

abbrev Gℚ := Field.absoluteGaloisGroup ℚ
abbrev AC := AlgebraicClosure ℚ
noncomputable abbrev gM {F₁ F₂ : Type} [Field F₁] [Field F₂] (f : F₁ →+* F₂) := Field.absoluteGaloisGroup.map f

variable {F : Type*} [Field F]

abbrev tx (C : VariableChange F) (x : F) : F := (C.u : F) ^ 2 * x + C.r
abbrev ty (C : VariableChange F) (x y : F) : F := (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t

lemma vc_ns (W : Affine F) [W.IsElliptic] (C : VariableChange F) (x y : F) :
    W.Nonsingular (tx C x) (ty C x y) ↔ (C • W).Nonsingular x y := by
  have hu := C.u.ne_zero
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular, equation_iff', equation_iff']
  have h : ty C x y ^ 2 + W.a₁ * tx C x * ty C x y + W.a₃ * ty C x y -
      (tx C x ^ 3 + W.a₂ * tx C x ^ 2 + W.a₄ * tx C x + W.a₆) =
      (C.u : F) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [tx, ty, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  change _ = 0 ↔ _ = 0; rw [h, mul_eq_zero, or_iff_right (pow_ne_zero 6 hu)]

lemma vc_negY (W : Affine F) (C : VariableChange F) (x y : F) :
    W.negY (tx C x) (ty C x y) = ty C x ((C • W).negY x y) := by
  simp only [tx, ty, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [C.u.ne_zero]; ring

lemma vc_slope [DecidableEq F] (W : Affine F) (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).Equation x₁ y₁) (h₂ : (C • W).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂)) :
    W.slope (tx C x₁) (tx C x₂) (ty C x₁ y₁) (ty C x₂ y₂) = (C.u : F) * (C • W).slope x₁ x₂ y₁ y₂ + C.s := by
  have hu := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    obtain rfl := (Y_eq_of_X_eq h₁ h₂ rfl).resolve_right hy
    have hd : y₁ - (C • W).negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hd' : ty C x₁ y₁ - W.negY (tx C x₁) (ty C x₁ y₁) = (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₁) := by
      rw [vc_negY]; simp only [ty]; ring
    have hy' : ty C x₁ y₁ ≠ W.negY (tx C x₁) (ty C x₁ y₁) := sub_ne_zero.mp (hd' ▸ mul_ne_zero (pow_ne_zero 3 hu) hd)
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy, hd']; field_simp [hu, hd]
    simp only [negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  · have hx' : tx C x₁ ≠ tx C x₂ := fun h => hx <| sub_eq_zero.mp <|
      (mul_eq_zero.mp (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at h; linear_combination h)).resolve_left (pow_ne_zero 2 hu)
    rw [slope_of_X_ne hx', slope_of_X_ne hx, show tx C x₁ - tx C x₂ = (C.u : F) ^ 2 * (x₁ - x₂) by simp only [tx]; ring]
    simp only [ty]; field_simp [hu, sub_ne_zero.mpr hx]; ring

noncomputable def vcHom [DecidableEq F] (W : Affine F) [W.IsElliptic] (C : VariableChange F) :
    (C • W).Point →+ W.Point where
  toFun | .zero => .zero | .some x y h => .some (tx C x) (ty C x y) ((vc_ns W C x y).mpr h)
  map_zero' := rfl
  map_add' P Q := by
    have hu := C.u.ne_zero
    cases P with
    | zero => simp only [← Point.zero_def, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp only [← Point.zero_def, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂
        · rcases hxy with ⟨rfl, rfl⟩
          rw [Point.add_of_Y_eq rfl rfl, Point.add_of_Y_eq rfl (vc_negY W C x₁ y₂).symm]; rfl
        · have hxy' : ¬(tx C x₁ = tx C x₂ ∧ ty C x₁ y₁ = W.negY (tx C x₂) (ty C x₂ y₂)) := fun ⟨hx, hy⟩ => by
            obtain rfl : x₁ = x₂ := sub_eq_zero.mp <| (mul_eq_zero.mp
              (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at hx; linear_combination hx)).resolve_left (pow_ne_zero 2 hu)
            rw [vc_negY] at hy
            exact hxy ⟨rfl, sub_eq_zero.mp <| (mul_eq_zero.mp
              (show (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₂) = 0 by simp only [ty] at hy; linear_combination hy)).resolve_left (pow_ne_zero 3 hu)⟩
          rw [Point.add_some hxy, Point.add_some hxy']; dsimp only; rw [Point.some.injEq, vc_slope W C h₁.1 h₂.1 hxy]
          set m := (C • W).slope x₁ x₂ y₁ y₂
          have hX : tx C ((C • W).addX x₁ x₂ m) = W.addX (tx C x₁) (tx C x₂) ((C.u : F) * m + C.s) := by
            simp only [tx, addX, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
          refine ⟨hX, ?_⟩
          rw [addY, addY, ← hX, show W.negAddY (tx C x₁) (tx C x₂) (ty C x₁ y₁) ((C.u : F) * m + C.s) =
            ty C ((C • W).addX x₁ x₂ m) ((C • W).negAddY x₁ x₂ y₁ m) by simp only [negAddY, ← hX, tx, ty]; ring, vc_negY]

lemma vcMap_some [DecidableEq F] {W₁ W₂ : Affine F} [W₁.IsElliptic] (C : VariableChange F) (hW : C • W₁ = W₂)
    (x y : F) (h : W₂.Nonsingular x y) :
    (hW ▸ vcHom W₁ C) (.some x y h) = .some (tx C x) (ty C x y) ((vc_ns W₁ C x y).mpr (hW ▸ h)) := by
  subst hW; rfl

open scoped Classical in
noncomputable def vcRep (E₁ E₂ : Affine ℚ) [E₁.IsElliptic] [E₂.IsElliptic] (C : VariableChange ℚ) (hC : C • E₁ = E₂) :
    E₂.galoisRepresentation ⟶ E₁.galoisRepresentation := by
  have : (E₁⁄AC).IsElliptic := ⟨by change IsUnit (E₁.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E₁.isUnit_Δ.map _⟩
  let CK := C.baseChange AC
  have hs : CK • (E₁⁄AC) = E₂⁄AC := (WeierstrassCurve.map_variableChange E₁ C _).trans (congrArg (·⁄AC) hC)
  let A := E₂.galoisRepresentation; let B := E₁.galoisRepresentation
  let e0 : (E₂⁄AC).Point →+ (E₁⁄AC).Point := hs ▸ vcHom (E₁⁄AC) CK
  have : DiscreteTopology A := ⟨rfl⟩
  refine ConcreteCategory.ofHom (C := TopRep ℤ Gℚ) (X := A) (Y := B)
    ⟨⟨AddMonoidHom.toIntLinearMap ⟨⟨e0, e0.map_zero⟩, e0.map_add⟩, continuous_of_discreteTopology⟩, fun σ => ?_⟩
  ext P; cases P with
  | zero => change e0 (Point.map σ.toAlgHom 0) = Point.map σ.toAlgHom (e0 0); rw [map_zero, map_zero, map_zero]
  | some x y h =>
    let φ := σ.toAlgHom
    change e0 (Point.map φ (.some x y h)) = Point.map φ (e0 (.some x y h))
    have h1 := vcMap_some CK hs x y h
    dsimp only [e0]; rw [Point.map_some, vcMap_some CK hs, h1, Point.map_some, Point.some.injEq]
    simp only [tx, ty, map_add, map_mul, map_pow, show φ (CK.u : AC) = (CK.u : AC) from φ.commutes (C.u : ℚ),
      show φ CK.r = CK.r from φ.commutes C.r, show φ CK.s = CK.s from φ.commutes C.s,
      show φ CK.t = CK.t from φ.commutes C.t, and_self]

def resId {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X Y : TopRep ℤ H} (u : X ⟶ Y) :
    TopRep.res (ContinuousMonoidHom.id H : H →* H) X ⟶ Y :=
  ConcreteCategory.ofHom (C := TopRep ℤ H) (X := TopRep.res (ContinuousMonoidHom.id H : H →* H) X) (Y := Y) u.hom

theorem finite_sha2_of_vc
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ)
    (h : Finite {x : (C • E).tateShafarevich // (2 : ℕ) • x = 0}) :
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} := by
  classical
  have : (C • E).IsElliptic := inferInstance
  let f := vcRep (C • E) E C⁻¹ (inv_smul_smul C E)
  let g := vcRep E (C • E) C rfl
  have hgf : ∀ P : E.galoisRepresentation, g.hom (f.hom P) = P := fun P => by
    cases P with
    | zero => change g.hom (f.hom 0) = 0; simp
    | some x y h =>
      have : (E⁄AC).IsElliptic := ⟨by change IsUnit (E.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E.isUnit_Δ.map _⟩
      have : ((C • E)⁄AC).IsElliptic := ⟨by change IsUnit ((C • E).map _).Δ; rw [WeierstrassCurve.map_Δ]; exact (C • E).isUnit_Δ.map _⟩
      have hs1 : C⁻¹.baseChange AC • ((C • E)⁄AC) = E⁄AC :=
        (WeierstrassCurve.map_variableChange (C • E) C⁻¹ (algebraMap ℚ AC)).trans (congrArg (·⁄AC) (inv_smul_smul C E))
      have hs2 : C.baseChange AC • (E⁄AC) = (C • E)⁄AC :=
        WeierstrassCurve.map_variableChange E C (algebraMap ℚ AC)
      have h1 := vcMap_some (C⁻¹.baseChange AC) hs1 x y h
      have h2 := vcMap_some (C.baseChange AC) hs2 (tx (C⁻¹.baseChange AC) x) (ty (C⁻¹.baseChange AC) x y)
      change (hs2 ▸ vcHom (E⁄AC) (C.baseChange AC)) ((hs1 ▸ vcHom ((C • E)⁄AC) (C⁻¹.baseChange AC)) (.some x y h)) = Point.some x y h
      rw [h1, h2]; refine (Point.some.injEq _ _ _ _ _ _).mpr ?_
      let CK := C.baseChange AC
      rw [show C⁻¹.baseChange AC = CK⁻¹ from (VariableChange.mapHom _).map_inv C, VariableChange.inv_def]
      simp only [tx, ty, val_inv_eq_inv_val]; constructor <;> (field_simp [CK.u.ne_zero]; ring)
  let F1 := ContinuousCohomology.map (ContinuousMonoidHom.id Gℚ) (resId f) 1
  let G1 := ContinuousCohomology.map (ContinuousMonoidHom.id Gℚ) (resId g) 1
  have hGF : CategoryStruct.comp F1 G1 = 𝟙 _ := by
    rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_id]; congr 1; ext P; exact hgf P
  have hsha : ∀ x : E.tateShafarevich, F1.hom x.1 ∈ (C • E).tateShafarevich := fun x => by
    have hnat : ∀ (L : Type) [Field L] [Algebra ℚ L],
        (ContinuousCohomology.map (gM (algebraMap ℚ L)) (𝟙 _) 1).hom x.1 = 0 →
        (ContinuousCohomology.map (gM (algebraMap ℚ L)) (𝟙 _) 1).hom (F1.hom x.1) = 0 := fun L _ _ hx0 => by
      let φ := gM (algebraMap ℚ L)
      have hc := congr_hom (show CategoryStruct.comp F1 (ContinuousCohomology.map φ (𝟙 _) 1) =
          CategoryStruct.comp (ContinuousCohomology.map φ (𝟙 _) 1)
            (ContinuousCohomology.map (ContinuousMonoidHom.id _) (resId ((resFunctor (φ : Field.absoluteGaloisGroup L →* Gℚ)).map f)) 1) by
        rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]; congr 1) x.1
      simp only [ConcreteCategory.comp_apply] at hc; rw [hc, hx0, map_zero]
    exact ⟨(mem_tateShafarevich _ _ _ _).mpr fun v => hnat v.Completion ((mem_tateShafarevich _ _ _ _).mp x.2.1 v),
      (mem_tateShafarevich _ _ _ _).mpr fun v => hnat (v.adicCompletion ℚ) ((mem_tateShafarevich _ _ _ _).mp x.2.2 v)⟩
  refine Finite.of_injective (fun x : {x : E.tateShafarevich // (2 : ℕ) • x = 0} =>
      (⟨⟨F1.hom x.1.1, hsha x.1⟩, Subtype.ext (by
        change (2 : ℕ) • F1.hom x.1.1 = 0
        rw [← map_nsmul, show (2 : ℕ) • x.1.1 = 0 from congrArg Subtype.val x.2, map_zero])⟩ :
      {x : (C • E).tateShafarevich // (2 : ℕ) • x = 0})) fun x₁ x₂ h12 => Subtype.ext (Subtype.ext ?_)
  have h1 := congr_hom hGF x₁.1.1; have h2 := congr_hom hGF x₂.1.1
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h1 h2
  exact h1.symm.trans ((congrArg G1.hom (congrArg (fun z => z.1.1) h12)).trans h2)

end OMA_VCSha2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1.H1 :=
  fun E _ C h => OMA_VCSha2.finite_sha2_of_vc E C h
