import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3
import Mathlib

/-!
Rational 2-isogeny transfer of `Sha` for elliptic curves over `ℚ` with full rational 2-torsion.
-/

namespace OMA_VeluSha

open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve WeierstrassCurve.Affine
open ConcreteCategory (congr_hom)
open Units (val_inv_eq_inv_val)

abbrev AC := AlgebraicClosure ℚ
abbrev Gℚ := Field.absoluteGaloisGroup ℚ
noncomputable abbrev gM {F₁ F₂ : Type} [Field F₁] [Field F₂] (f : F₁ →+* F₂) := Field.absoluteGaloisGroup.map f

section Cohomology

open scoped Classical

lemma resMap_add {k G H : Type} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f g : res φ X ⟶ Y) (i : ℕ) :
    resolutionMap φ (f + g) i = resolutionMap φ f i + resolutionMap φ g i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [resolutionMap_succ, resolutionMap_succ, resolutionMap_succ, ih]; ext F x; rfl

lemma cohMap_add {k G H : Type} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f g : res φ X ⟶ Y) (n : ℕ) :
    ContinuousCohomology.map φ (f + g) n = ContinuousCohomology.map φ f n + ContinuousCohomology.map φ g n := by
  have hc : cochainsMap φ (f + g) = cochainsMap φ f + cochainsMap φ g := by
    ext i v; exact Subtype.ext (congr($(resMap_add φ f g (i + 1)).hom v.1))
  simp only [ContinuousCohomology.map, hc, HomologicalComplex.homologyMap_add]

noncomputable def galHom {E V : Affine ℚ} (φ : (E⁄AC).Point →+ (V⁄AC).Point)
    (hφ : ∀ (σ : Gℚ) (P : (E⁄AC).Point), φ (Point.map σ.toAlgHom P) = Point.map σ.toAlgHom (φ P)) :
    E.galoisRepresentation ⟶ V.galoisRepresentation :=
  ConcreteCategory.ofHom (C := TopRep ℤ Gℚ) (X := E.galoisRepresentation) (Y := V.galoisRepresentation)
    { toLinearMap := φ.toIntLinearMap
      cont := by let : DiscreteTopology E.galoisRepresentation.V := ⟨rfl⟩; exact continuous_of_discreteTopology
      isIntertwining' := fun σ => by ext P; exact hφ σ P }

def resId {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X Y : TopRep ℤ H} (u : X ⟶ Y) :
    res (ContinuousMonoidHom.id H : H →* H) X ⟶ Y :=
  ConcreteCategory.ofHom (C := TopRep ℤ H) (X := res (ContinuousMonoidHom.id H : H →* H) X) (Y := Y) u.hom

noncomputable def shaMap {E V : Affine ℚ} (Φ : E.galoisRepresentation ⟶ V.galoisRepresentation) :
    E.tateShafarevich →+ V.tateShafarevich :=
  ((ContinuousCohomology.map (ContinuousMonoidHom.id Gℚ) (resId Φ) 1).hom.toAddMonoidHom.comp
    E.tateShafarevich.subtype).codRestrict V.tateShafarevich fun ⟨x, hx⟩ => by
    let F1 := ContinuousCohomology.map (ContinuousMonoidHom.id Gℚ) (resId Φ) 1
    have hnat : ∀ (L : Type) [Field L] [Algebra ℚ L],
        (ContinuousCohomology.map (gM (algebraMap ℚ L)) (𝟙 _) 1).hom x = 0 →
        (ContinuousCohomology.map (gM (algebraMap ℚ L)) (𝟙 _) 1).hom (F1.hom x) = 0 := fun L _ _ hx0 => by
      let ψ := gM (algebraMap ℚ L)
      have hc := congr_hom (show CategoryStruct.comp F1 (ContinuousCohomology.map ψ (𝟙 _) 1) =
          CategoryStruct.comp (ContinuousCohomology.map ψ (𝟙 _) 1)
            (ContinuousCohomology.map (ContinuousMonoidHom.id _) (resId ((resFunctor (ψ : Field.absoluteGaloisGroup L →* Gℚ)).map Φ)) 1) by
        rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]; congr 1) x
      simp only [ConcreteCategory.comp_apply] at hc; rw [hc, hx0, map_zero]
    exact ⟨(mem_tateShafarevich _ _ _ _).mpr fun v => hnat v.Completion ((mem_tateShafarevich _ _ _ _).mp hx.1 v),
      (mem_tateShafarevich _ _ _ _).mpr fun v => hnat (v.adicCompletion ℚ) ((mem_tateShafarevich _ _ _ _).mp hx.2 v)⟩

lemma sha_of_isogeny {E V : Affine ℚ}
    (φ : (E⁄AC).Point →+ (V⁄AC).Point) (ψ : (V⁄AC).Point →+ (E⁄AC).Point)
    (hφ : ∀ (σ : Gℚ) (P : (E⁄AC).Point), φ (Point.map σ.toAlgHom P) = Point.map σ.toAlgHom (φ P))
    (hψ : ∀ (σ : Gℚ) (Q : (V⁄AC).Point), ψ (Point.map σ.toAlgHom Q) = Point.map σ.toAlgHom (ψ Q))
    (hψφ : ∀ P, ψ (φ P) = P + P) :
    ∃ (f : E.tateShafarevich →+ V.tateShafarevich) (g : V.tateShafarevich →+ E.tateShafarevich),
      ∀ x : E.tateShafarevich, g (f x) = (2 : ℕ) • x := by
  let Φ := galHom φ hφ; let Ψ := galHom ψ hψ
  refine ⟨shaMap Φ, shaMap Ψ, fun x => Subtype.ext ?_⟩
  have h2 : CategoryStruct.comp
      (ContinuousCohomology.map (ContinuousMonoidHom.id Gℚ) (resId Φ) 1)
      (ContinuousCohomology.map (ContinuousMonoidHom.id Gℚ) (resId Ψ) 1) = 𝟙 _ + 𝟙 _ := by
    have hadd := cohMap_add (X := E.galoisRepresentation) (Y := E.galoisRepresentation)
      (ContinuousMonoidHom.id Gℚ) (𝟙 E.galoisRepresentation) (𝟙 E.galoisRepresentation) 1
    rw [ContinuousCohomology.map_id] at hadd
    rw [← ContinuousCohomology.map_comp, ← hadd]; congr 1; ext P; exact hψφ P
  have hx := congr_hom h2 x.1; simp only [ConcreteCategory.comp_apply] at hx
  exact hx.trans (two_nsmul x.1).symm

end Cohomology

section VC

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

noncomputable def vcMap [DecidableEq F] {W₁ W₂ : Affine F} [W₁.IsElliptic] (C : VariableChange F) (hW : C • W₁ = W₂) :
    W₂.Point →+ W₁.Point := hW ▸ vcHom W₁ C

lemma vcMap_some [DecidableEq F] {W₁ W₂ : Affine F} [W₁.IsElliptic] (C : VariableChange F) (hW : C • W₁ = W₂)
    (x y : F) (h : W₂.Nonsingular x y) :
    vcMap C hW (.some x y h) = .some (tx C x) (ty C x y) ((vc_ns W₁ C x y).mpr (hW ▸ h)) := by subst hW; rfl

lemma vcMap_gal [DecidableEq AC] {W₁ W₂ : Affine ℚ} [W₁.IsElliptic] (C : VariableChange ℚ) (hC : C • W₁ = W₂) :
    have : (W₁⁄AC).IsElliptic := ⟨by change IsUnit (W₁.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact W₁.isUnit_Δ.map _⟩
    let hW : C.baseChange AC • (W₁⁄AC) = W₂⁄AC := (WeierstrassCurve.map_variableChange W₁ C _).trans (congrArg (·⁄AC) hC)
    ∀ (σ : Gℚ) (P : (W₂⁄AC).Point), vcMap (C.baseChange AC) hW (Point.map σ.toAlgHom P) = Point.map σ.toAlgHom (vcMap (C.baseChange AC) hW P) := by
  intro _ hW σ P
  cases P with
  | zero => change vcMap _ _ (Point.map σ.toAlgHom 0) = Point.map σ.toAlgHom (vcMap _ _ 0); rw [map_zero, map_zero, map_zero]
  | some x y h =>
    rw [Point.map_some, vcMap_some, vcMap_some, Point.map_some, Point.some.injEq]
    simp only [tx, ty, map_add, map_mul, map_pow,
      show σ.toAlgHom ((C.baseChange AC).u : AC) = ((C.baseChange AC).u : AC) from σ.toAlgHom.commutes (C.u : ℚ),
      show σ.toAlgHom (C.baseChange AC).r = (C.baseChange AC).r from σ.toAlgHom.commutes C.r,
      show σ.toAlgHom (C.baseChange AC).s = (C.baseChange AC).s from σ.toAlgHom.commutes C.s,
      show σ.toAlgHom (C.baseChange AC).t = (C.baseChange AC).t from σ.toAlgHom.commutes C.t, and_self]

end VC

section TwoIsogeny

variable {F : Type*} [Field F]

abbrev sc (a b : F) : Affine F := ⟨0, a, 0, b, 0⟩
abbrev iX (x y : F) : F := y ^ 2 / x ^ 2
abbrev iY (b x y : F) : F := y * (x ^ 2 - b) / x ^ 2

lemma sc_ell [CharZero F] {a b : F} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) : (sc a b).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  rw [show (sc a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) by simp only [Δ, b₂, b₄, b₆, b₈]; ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)) hd

lemma sc_eq (a b x y : F) : (sc a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by rw [equation_iff]; simp
lemma sc_negY (a b x y : F) : (sc a b).negY x y = -y := by simp [negY]
lemma sc_y0 {a b y : F} (h : (sc a b).Equation 0 y) : y = 0 := sq_eq_zero_iff.mp (by simpa [sc_eq] using h)

lemma iso_eq {a b x y : F} (hx : x ≠ 0) (heq : (sc a b).Equation x y) :
    (sc (-2 * a) (a ^ 2 - 4 * b)).Equation (iX x y) (iY b x y) := by
  rw [sc_eq] at heq ⊢
  have hX : iX x y = x + a + b / x := by field_simp; linear_combination heq
  rw [show iX x y ^ 3 + -2 * a * iX x y ^ 2 + (a ^ 2 - 4 * b) * iX x y = iX x y * ((iX x y - a) ^ 2 - 4 * b) by ring, hX]
  field_simp; linear_combination (x ^ 2 - b) ^ 2 * heq

noncomputable def isoFun [CharZero F] [DecidableEq F] (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (sc a b).Point → (sc (-2 * a) (a ^ 2 - 4 * b)).Point
  | .zero => 0
  | .some x y h =>
    if hx : x = 0 then 0
    else
      have : (sc (-2 * a) (a ^ 2 - 4 * b)).IsElliptic :=
        sc_ell hd (by convert mul_ne_zero (show (16 : F) ≠ 0 by norm_num) hb using 1; ring)
      .some (iX x y) (iY b x y) ((sc (-2 * a) (a ^ 2 - 4 * b)).equation_iff_nonsingular.mp (iso_eq hx h.1))

lemma isoFun_neg [CharZero F] [DecidableEq F] (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (P : (sc a b).Point) :
    isoFun a b hb hd (-P) = -isoFun a b hb hd P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [Point.neg_some, isoFun]; split_ifs
    · rfl
    · simp only [Point.neg_some, Point.some.injEq, sc_negY, iX, iY]; exact ⟨by ring, by ring⟩

noncomputable def origPt [CharZero F] (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) : (sc a b).Point :=
  have : (sc a b).IsElliptic := sc_ell hb hd
  .some 0 0 ((sc a b).equation_iff_nonsingular.mp (by rw [sc_eq]; ring))

lemma add_orig [CharZero F] [DecidableEq F] {a b x y : F} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (hx : x ≠ 0)
    (h : (sc a b).Nonsingular x y) :
    ∃ h' : (sc a b).Nonsingular (b / x) (-b * y / x ^ 2),
      Point.some x y h + origPt a b hb hd = .some (b / x) (-b * y / x ^ 2) h' := by
  have : (sc a b).IsElliptic := sc_ell hb hd
  have h0 : (sc a b).Nonsingular 0 0 := (sc a b).equation_iff_nonsingular.mp (by rw [sc_eq]; ring)
  have hx3 : (sc a b).addX x 0 ((sc a b).slope x 0 y 0) = b / x := by
    rw [slope_of_X_ne hx]; simp only [addX, sub_zero]
    have heq := (sc_eq a b x y).mp h.1; change (y / x) ^ 2 + 0 * (y / x) - a - x = b / x
    field_simp; linear_combination heq
  have hy3 : (sc a b).addY x 0 y ((sc a b).slope x 0 y 0) = -b * y / x ^ 2 := by
    rw [addY, negAddY, sc_negY, hx3, slope_of_X_ne hx]; simp only [sub_zero]; field_simp; ring
  refine ⟨by rw [← hx3, ← hy3]; exact nonsingular_add h h0 (fun hxy => hx hxy.1), ?_⟩
  simp only [origPt]; rw [Point.add_of_X_ne hx, Point.some.injEq]; exact ⟨hx3, hy3⟩

lemma isoFun_add_orig [CharZero F] [DecidableEq F] (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (P : (sc a b).Point) :
    isoFun a b hb hd (P + origPt a b hb hd) = isoFun a b hb hd P := by
  cases P with
  | zero => change isoFun a b hb hd (0 + origPt a b hb hd) = 0; rw [zero_add]; simp [origPt, isoFun]
  | some x y h =>
    by_cases hx : x = 0
    · subst hx; obtain rfl := sc_y0 h.1
      rw [show Point.some 0 0 h = origPt a b hb hd from rfl,
        show origPt a b hb hd + origPt a b hb hd = 0 from Point.add_of_Y_eq rfl (by simp)]
      simp [origPt, isoFun]
    · obtain ⟨h', hadd⟩ := add_orig hb hd hx h
      rw [hadd]; simp only [isoFun, dif_neg hx, dif_neg (div_ne_zero hb hx), Point.some.injEq, iX, iY]
      exact ⟨by field_simp, by field_simp; ring⟩

lemma vieta_xy [CharZero F] {a b x₁ x₂ x₃ ℓ m : F} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hp : x₁ * x₂ - b ≠ 0) (hm : m ≠ 0)
    (h1 : ℓ ^ 2 = a + x₁ + x₂ + x₃) (h2 : 2 * ℓ * m = b - x₁ * x₂ - x₂ * x₃ - x₃ * x₁) (h3 : m ^ 2 = x₁ * x₂ * x₃) :
    let X₁ := x₁ + a + b / x₁; let X₂ := x₂ + a + b / x₂; let X₃ := x₃ + a + b / x₃
    let L := (x₁ * x₂ * (x₁ * x₂ + b) * ℓ + b * (x₁ + x₂) * m) / (x₁ * x₂ * (x₁ * x₂ - b))
    X₃ = L ^ 2 - (-2 * a) - X₁ - X₂ ∧
      -(ℓ * x₃ + m) * (x₃ ^ 2 - b) / x₃ ^ 2 = -(L * (X₃ - X₁) + (ℓ * x₁ + m) * (x₁ ^ 2 - b) / x₁ ^ 2) := by
  intro X₁ X₂ X₃ L
  have hsyz : (b - x₁ * x₂ - x₂ * x₃ - x₃ * x₁) ^ 2 - 4 * (a + x₁ + x₂ + x₃) * (x₁ * x₂ * x₃) = 0 := by
    linear_combination -(2 * ℓ * m + (b - x₁ * x₂ - x₂ * x₃ - x₃ * x₁)) * h2 + 4 * m ^ 2 * h1 + 4 * (a + x₁ + x₂ + x₃) * h3
  constructor
  · dsimp only [X₁, X₂, X₃, L]; field_simp
    linear_combination -(x₁ ^ 2 * x₂ ^ 2 * (x₁ * x₂ + b) ^ 2 * x₃) * h1 -
      (b * x₁ * x₂ * (x₁ + x₂) * (x₁ * x₂ + b) * x₃) * h2 - (b ^ 2 * (x₁ + x₂) ^ 2 * x₃) * h3 + b * x₁ ^ 2 * x₂ ^ 2 * hsyz
  · apply mul_left_cancel₀ hm; dsimp only [X₁, X₃, L]
    have h20 : (2 : F) ≠ 0 := by norm_num
    field_simp; apply mul_left_cancel₀ h20; clear h1 hx₁ hx₂ hx₃ hp hm hsyz h20; grind

lemma vieta_finish [CharZero F] {a b x₁ x₂ x₃ ℓ m L y₁ y₃ X₁ X₂ : F}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0) (hp : x₁ * x₂ - b ≠ 0) (hm : m ≠ 0)
    (h1 : ℓ ^ 2 = a + x₁ + x₂ + x₃) (h2 : 2 * ℓ * m = b - x₁ * x₂ - x₂ * x₃ - x₃ * x₁) (h3 : m ^ 2 = x₁ * x₂ * x₃)
    (hy₁ : y₁ = ℓ * x₁ + m) (hy₃ : y₃ = -(ℓ * x₃ + m)) (hX₁ : X₁ = x₁ + a + b / x₁) (hX₂ : X₂ = x₂ + a + b / x₂)
    (hL : L = (x₁ * x₂ * (x₁ * x₂ + b) * ℓ + b * (x₁ + x₂) * m) / (x₁ * x₂ * (x₁ * x₂ - b))) :
    iX x₃ y₃ = L ^ 2 - (-2 * a) - X₁ - X₂ ∧ iY b x₃ y₃ = -(L * ((L ^ 2 - (-2 * a) - X₁ - X₂) - X₁) + iY b x₁ y₁) := by
  have heq3 : y₃ ^ 2 = x₃ ^ 3 + a * x₃ ^ 2 + b * x₃ := by rw [hy₃]; linear_combination x₃ ^ 2 * h1 + x₃ * h2 + h3
  have hX3t : iX x₃ y₃ = x₃ + a + b / x₃ := by field_simp; linear_combination heq3
  have hv := vieta_xy hx₁ hx₂ hx₃ hp hm h1 h2 h3
  refine ⟨by rw [hX3t, hL, hX₁, hX₂]; exact hv.1, ?_⟩
  rw [hL, hX₁, hX₂, ← hv.1, iY, iY, hy₁, hy₃]; exact hv.2

lemma iso_dbl_coords [CharZero F] {a b x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hxb : x ^ 2 ≠ b)
    (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    let ℓ := (3 * x ^ 2 + 2 * a * x + b) / (2 * y); let x3 := ℓ ^ 2 - a - 2 * x; let y3 := -(ℓ * (x3 - x) + y)
    let L := (3 * iX x y ^ 2 + 2 * (-2 * a) * iX x y + (a ^ 2 - 4 * b)) / (2 * iY b x y)
    x3 ≠ 0 ∧ iX x3 y3 = L ^ 2 - (-2 * a) - iX x y - iX x y ∧
      iY b x3 y3 = -(L * ((L ^ 2 - (-2 * a) - iX x y - iX x y) - iX x y) + iY b x y) := by
  intro ℓ x3 y3 L
  have hxb' : x ^ 2 - b ≠ 0 := sub_ne_zero.mpr hxb
  have hx3 : x3 ≠ 0 := (show x3 = (x ^ 2 - b) ^ 2 / (4 * y ^ 2) by
    dsimp only [x3, ℓ]; field_simp; linear_combination -(16 * a + 32 * x) * heq) ▸
    div_ne_zero (pow_ne_zero 2 hxb') (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
  let m := y - ℓ * x
  have hy_eq : y = ℓ * x + m := by dsimp [m]; ring
  have h1 : ℓ ^ 2 = a + x + x + x3 := by dsimp [x3]; ring
  have h2 : 2 * ℓ * m = b - x * x - x * x3 - x3 * x := by
    have h2y : 2 * ℓ * (ℓ * x + m) = 3 * x ^ 2 + 2 * a * x + b := by rw [← hy_eq]; dsimp [ℓ]; field_simp
    linear_combination h2y - 2 * x * h1
  have h3 : m ^ 2 = x * x * x3 := by
    have hP : x ^ 3 + a * x ^ 2 + b * x - (ℓ * x + m) ^ 2 = 0 := by rw [← hy_eq, heq, sub_self]
    linear_combination -hP + x ^ 2 * h1 - x * h2
  have hm : m ≠ 0 := fun hm0 => mul_ne_zero (mul_ne_zero hx hx) hx3 (by rw [hm0, zero_pow (by norm_num : 2 ≠ 0)] at h3; exact h3.symm)
  have hX : iX x y = x + a + b / x := by field_simp; linear_combination heq
  have hY : iY b x y ≠ 0 := div_ne_zero (mul_ne_zero hy hxb') (pow_ne_zero 2 hx)
  have hL : L = (x * x * (x * x + b) * ℓ + b * (x + x) * m) / (x * x * (x * x - b)) := by
    dsimp only [L]; rw [hX, show m = y - ℓ * x from rfl]; dsimp only [ℓ, iY]
    have : x * x - b ≠ 0 := by convert hxb' using 1; ring
    field_simp; linear_combination -4 * b * heq
  exact ⟨hx3, vieta_finish hx hx hx3 (by convert hxb' using 1; ring) hm h1 h2 h3 hy_eq (by dsimp [y3, m]; ring) hX hX hL⟩

lemma iso_add_coords [CharZero F] {a b x₁ y₁ x₂ y₂ : F} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx12 : x₁ ≠ x₂) (hp : x₁ * x₂ ≠ b)
    (heq₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ ^ 2 + b * x₁) (heq₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ ^ 2 + b * x₂) :
    let ℓ := (y₁ - y₂) / (x₁ - x₂); let x3 := ℓ ^ 2 - a - x₁ - x₂; let y3 := -(ℓ * (x3 - x₁) + y₁)
    let L := (iY b x₁ y₁ - iY b x₂ y₂) / (iX x₁ y₁ - iX x₂ y₂)
    iX x₁ y₁ ≠ iX x₂ y₂ ∧ x3 ≠ 0 ∧ iX x3 y3 = L ^ 2 - (-2 * a) - iX x₁ y₁ - iX x₂ y₂ ∧
      iY b x3 y3 = -(L * ((L ^ 2 - (-2 * a) - iX x₁ y₁ - iX x₂ y₂) - iX x₁ y₁) + iY b x₁ y₁) := by
  intro ℓ x3 y3 L
  have hx12' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12; have hp' : x₁ * x₂ - b ≠ 0 := sub_ne_zero.mpr hp
  let m := y₁ - ℓ * x₁
  have hy₁ : y₁ = ℓ * x₁ + m := by dsimp [m]; ring
  have hy₂ : y₂ = ℓ * x₂ + m := by dsimp [m, ℓ]; field_simp; ring
  have h1 : ℓ ^ 2 = a + x₁ + x₂ + x3 := by dsimp [x3]; ring
  have hP₁ : x₁ ^ 3 + a * x₁ ^ 2 + b * x₁ - (ℓ * x₁ + m) ^ 2 = 0 := by rw [← hy₁, heq₁, sub_self]
  have hP₂ : x₂ ^ 3 + a * x₂ ^ 2 + b * x₂ - (ℓ * x₂ + m) ^ 2 = 0 := by rw [← hy₂, heq₂, sub_self]
  have h2 : 2 * ℓ * m = b - x₁ * x₂ - x₂ * x3 - x3 * x₁ := by
    have hq := (mul_eq_zero.mp (show (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a * (x₁ + x₂) + b -
      ℓ ^ 2 * (x₁ + x₂) - 2 * ℓ * m) = 0 by linear_combination hP₁ - hP₂)).resolve_left hx12'
    linear_combination -hq - (x₁ + x₂) * h1
  have h3 : m ^ 2 = x₁ * x₂ * x3 := by linear_combination -hP₁ + x₁ ^ 2 * h1 - x₁ * h2
  have hm : m ≠ 0 := fun hm0 => by
    have h0 : x₁ * y₂ - x₂ * y₁ = 0 := by rw [hy₁, hy₂, hm0]; ring
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx₁ hx₂) (sub_ne_zero.mpr hx12.symm)) hp'
      (by linear_combination (x₁ * y₂ + x₂ * y₁) * h0 - x₁ ^ 2 * heq₂ + x₂ ^ 2 * heq₁)
  have hx3 : x3 ≠ 0 := fun hx30 => hm (sq_eq_zero_iff.mp (by rwa [hx30, mul_zero] at h3))
  have hX₁ : iX x₁ y₁ = x₁ + a + b / x₁ := by field_simp; linear_combination heq₁
  have hX₂ : iX x₂ y₂ = x₂ + a + b / x₂ := by field_simp; linear_combination heq₂
  have hXd : iX x₁ y₁ - iX x₂ y₂ = (x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂) := by rw [hX₁, hX₂]; field_simp; ring
  have hXne : iX x₁ y₁ ≠ iX x₂ y₂ := sub_ne_zero.mp (hXd ▸ div_ne_zero (mul_ne_zero hx12' hp') (mul_ne_zero hx₁ hx₂))
  have hL : L = (x₁ * x₂ * (x₁ * x₂ + b) * ℓ + b * (x₁ + x₂) * m) / (x₁ * x₂ * (x₁ * x₂ - b)) := by
    dsimp [L, iY]; rw [hXd, hy₁, hy₂]; field_simp; ring
  exact ⟨hXne, hx3, vieta_finish hx₁ hx₂ hx3 hp' hm h1 h2 h3 hy₁ (by dsimp [y3, m]; ring) hX₁ hX₂ hL⟩

lemma sc_slope_dbl [CharZero F] [DecidableEq F] {a b x y : F} (hy : y ≠ (sc a b).negY x y) :
    (sc a b).slope x x y y = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by rw [slope_of_Y_ne rfl hy]; simp; ring

lemma sc_addX (a b x₁ x₂ m : F) : (sc a b).addX x₁ x₂ m = m ^ 2 - a - x₁ - x₂ := by simp [addX]

lemma isoFun_dbl [CharZero F] [DecidableEq F] (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (P : (sc a b).Point) :
    isoFun a b hb hd (P + P) = isoFun a b hb hd P + isoFun a b hb hd P := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · subst hx; obtain rfl := sc_y0 h.1
      rw [show Point.some 0 0 h = origPt a b hb hd from rfl,
        show origPt a b hb hd + origPt a b hb hd = 0 from Point.add_of_Y_eq rfl (by simp)]
      simp [origPt, isoFun]
    · by_cases hy : y = 0
      · subst hy; rw [Point.add_self_of_Y_eq (by simp)]; simp only [isoFun, dif_neg hx]
        exact (Point.add_self_of_Y_eq (by simp [iY])).symm
      · by_cases hxb : x ^ 2 = b
        · obtain ⟨h', hadd⟩ := add_orig hb hd hx h
          rcases Point.X_eq_iff.mp (show x = b / x by rw [eq_div_iff hx, ← hxb]; ring) with heq | heq
          · exact absurd (left_eq_add.mp (hadd.trans heq.symm).symm) (Point.some_ne_zero _)
          · have h2P : Point.some x y h + Point.some x y h = origPt a b hb hd := by
              have h1 : Point.some x y h + origPt a b hb hd = -Point.some x y h := by rw [hadd, ← neg_eq_iff_eq_neg.mpr heq]
              have h2 : Point.some x y h + Point.some x y h = -origPt a b hb hd := by
                have := congrArg (fun Q => Q + Point.some x y h - origPt a b hb hd) h1; abel_nf at this ⊢; exact this
              rw [h2]; simp only [origPt, Point.neg_some, sc_negY, neg_zero]
            rw [h2P]; simp only [origPt, isoFun, dif_neg hx]
            exact (Point.add_self_of_Y_eq (by simp only [sc_negY, iY, hxb, sub_self, mul_zero, zero_div, neg_zero])).symm
        · have hyneg : y ≠ (sc a b).negY x y := fun h0 => hy ((mul_eq_zero.mp (show (2 : F) * y = 0 by
            rw [sc_negY] at h0; linear_combination h0)).resolve_left (by norm_num))
          have hYne : iY b x y ≠ (sc (-2 * a) (a ^ 2 - 4 * b)).negY (iX x y) (iY b x y) := fun h0 =>
            div_ne_zero (mul_ne_zero hy (sub_ne_zero.mpr hxb)) (pow_ne_zero 2 hx)
              ((mul_eq_zero.mp (show (2 : F) * iY b x y = 0 by rw [sc_negY] at h0; linear_combination h0)).resolve_left (by norm_num))
          obtain ⟨hx3, hX3, hY3⟩ := iso_dbl_coords hx hy hxb ((sc_eq a b x y).mp h.1)
          rw [Point.add_self_of_Y_ne hyneg]; simp only [isoFun, dif_neg hx]; rw [Point.add_self_of_Y_ne hYne]
          have hx1 : (sc a b).addX x x ((sc a b).slope x x y y) = ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 - a - 2 * x := by
            rw [sc_addX, sc_slope_dbl hyneg]; ring
          rw [dif_neg (hx1 ▸ hx3), Point.some.injEq, addY, negAddY, sc_negY, addY, negAddY, sc_negY,
            hx1, sc_slope_dbl hyneg, sc_addX, sc_slope_dbl hYne]
          exact ⟨hX3, hY3⟩

noncomputable def isoHom [CharZero F] [DecidableEq F] (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (sc a b).Point →+ (sc (-2 * a) (a ^ 2 - 4 * b)).Point where
  toFun := isoFun a b hb hd
  map_zero' := rfl
  map_add' P Q := by
    cases P with
    | zero => change isoFun a b hb hd (0 + Q) = 0 + isoFun a b hb hd Q; rw [zero_add, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => change isoFun a b hb hd (_ + 0) = isoFun a b hb hd _ + 0; rw [add_zero, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hx₁ : x₁ = 0
        · subst hx₁; obtain rfl := sc_y0 h₁.1
          rw [show Point.some 0 0 h₁ = origPt a b hb hd from rfl, add_comm, isoFun_add_orig]; simp [origPt, isoFun]
        by_cases hx₂ : x₂ = 0
        · subst hx₂; obtain rfl := sc_y0 h₂.1
          rw [show Point.some 0 0 h₂ = origPt a b hb hd from rfl, isoFun_add_orig]; simp [origPt, isoFun]
        by_cases hx12 : x₁ = x₂
        · rcases Point.X_eq_iff.mp hx12 with heq | heq
          · rw [heq]; exact isoFun_dbl a b hb hd _
          · rw [heq, neg_add_cancel, isoFun_neg, neg_add_cancel]; rfl
        · by_cases hp : x₁ * x₂ = b
          · obtain ⟨h', hadd⟩ := add_orig hb hd hx₁ h₁
            rcases Point.X_eq_iff.mp (show b / x₁ = x₂ by rw [div_eq_iff hx₁]; linear_combination -hp) with heq | heq
            · rw [heq.symm.trans hadd.symm, ← add_assoc, isoFun_add_orig, isoFun_add_orig, isoFun_dbl]
            · rw [show Point.some x₂ y₂ h₂ = -(Point.some x₁ y₁ h₁ + origPt a b hb hd) by
                rw [hadd, neg_eq_iff_eq_neg.mp heq.symm], isoFun_neg, isoFun_add_orig, add_neg_cancel, neg_add, add_neg_cancel_left]
              simp [origPt, Point.neg_some, isoFun]
          · obtain ⟨hXne, hx3, hX3, hY3⟩ := iso_add_coords hx₁ hx₂ hx12 hp ((sc_eq a b x₁ y₁).mp h₁.1) ((sc_eq a b x₂ y₂).mp h₂.1)
            rw [Point.add_of_X_ne hx12]; simp only [isoFun, dif_neg hx₁, dif_neg hx₂]; rw [Point.add_of_X_ne hXne]
            rw [dif_neg (by rw [sc_addX, slope_of_X_ne hx12]; exact hx3), Point.some.injEq,
              addY, negAddY, sc_negY, addY, negAddY, sc_negY, sc_addX, sc_addX, slope_of_X_ne hx12, slope_of_X_ne hXne]
            exact ⟨hX3, hY3⟩

lemma isoHom_apply [CharZero F] [DecidableEq F] (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (P : (sc a b).Point) :
    isoHom a b hb hd P = isoFun a b hb hd P := rfl

noncomputable def scVC (F : Type*) [Field F] [CharZero F] : VariableChange F :=
  ⟨(Units.mk0 (2 : F) (by norm_num))⁻¹, 0, 0, 0⟩

lemma scVC_eq [CharZero F] (a b : F) : scVC F • sc a b = sc (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) := by
  ext <;> simp [scVC, variableChange_def] <;> ring

noncomputable def dualIso [CharZero F] [DecidableEq F] (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (sc (-2 * a) (a ^ 2 - 4 * b)).Point →+ (sc a b).Point :=
  have : (sc a b).IsElliptic := sc_ell hb hd
  have hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by convert mul_ne_zero (show (16 : F) ≠ 0 by norm_num) hb using 1; ring
  (vcMap (scVC F) (scVC_eq a b)).comp (isoHom (-2 * a) (a ^ 2 - 4 * b) hd hd')

lemma dualIso_comp [CharZero F] [DecidableEq F] (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (P : (sc a b).Point) :
    dualIso a b hb hd (isoHom a b hb hd P) = P + P := by
  have : (sc a b).IsElliptic := sc_ell hb hd
  cases P with
  | zero => simp only [← Point.zero_def, map_zero, add_zero]
  | some x y h =>
    by_cases hx : x = 0
    · subst hx; obtain rfl := sc_y0 h.1
      rw [isoHom_apply]; simp only [isoFun, dite_true, map_zero]; exact (Point.add_self_of_Y_eq (by simp)).symm
    · by_cases hy : y = 0
      · subst hy
        rw [dualIso, AddMonoidHom.comp_apply, isoHom_apply, isoHom_apply]
        simp only [isoFun, dif_neg hx, iX, zero_pow (by norm_num : 2 ≠ 0), zero_div, dite_true, map_zero]
        exact (Point.add_self_of_Y_eq (by simp)).symm
      · have hXne : iX x y ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
        have hyneg : y ≠ (sc a b).negY x y := fun h0 => hy ((mul_eq_zero.mp (show (2 : F) * y = 0 by
          rw [sc_negY] at h0; linear_combination h0)).resolve_left (by norm_num))
        rw [Point.add_self_of_Y_ne hyneg, dualIso, AddMonoidHom.comp_apply, isoHom_apply, isoHom_apply]
        simp only [isoFun, dif_neg hx, dif_neg hXne]; rw [vcMap_some]
        simp only [Point.some.injEq, tx, ty, scVC, val_inv_eq_inv_val, Units.val_mk0, add_zero, zero_mul, mul_zero]
        have hax : (sc a b).addX x x ((sc a b).slope x x y y) = ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 - a - 2 * x := by
          rw [sc_addX, sc_slope_dbl hyneg]; ring
        rw [addY, negAddY, sc_negY, hax, sc_slope_dbl hyneg]
        have heq := (sc_eq a b x y).mp h.1
        have hden : ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 - a - 2 * x = (x ^ 2 - b) ^ 2 / (4 * y ^ 2) := by
          field_simp; linear_combination -(16 * a + 32 * x) * heq
        rw [hden]; simp only [iX, iY]; refine ⟨by field_simp; ring, ?_⟩
        field_simp; clear hb hd h hx hy hXne hyneg hax hden; grind

end TwoIsogeny

lemma exists_short_of_full (E : Affine ℚ) [E.IsElliptic]
    (hfull : ∃ x y : E.Point, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0) :
    ∃ (C : VariableChange ℚ) (a b : ℚ), b < 0 ∧ C • E = sc a b := by
  let C₁ : VariableChange ℚ := ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩; let E₁ := C₁ • E
  have hE₁ : E₁.IsElliptic := inferInstance
  have ha₁ : E₁.a₁ = 0 := by simp [E₁, C₁, variableChange_def]; ring
  have ha₃ : E₁.a₃ = 0 := by simp [E₁, C₁, variableChange_def]; ring
  have h2r : ∀ P : E.Point, P ≠ 0 → (2 : ℕ) • P = 0 →
      ∃ (x : ℚ) (h : E.Nonsingular x (-(E.a₁ * x + E.a₃) / 2)),
        P = .some x (-(E.a₁ * x + E.a₃) / 2) h ∧ x ^ 3 + E₁.a₂ * x ^ 2 + E₁.a₄ * x + E₁.a₆ = 0 := fun P hP0 h2P => by
    cases P with
    | zero => exact (hP0 rfl).elim
    | some x y h =>
      have hy : y = -(E.a₁ * x + E.a₃) / 2 := by
        rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq, negY] at h2P; linarith
      subst hy; refine ⟨x, h, rfl, ?_⟩
      have heq := (equation_iff (W := E) x _).mp h.1
      simp only [E₁, C₁, variableChange_def, inv_one, Units.val_one]; linarith
  rcases hfull with ⟨P₁, P₂, hP₁0, hP₂0, hP₁₂, h2P₁, h2P₂⟩
  obtain ⟨x₁, _, hP₁, hf₁⟩ := h2r P₁ hP₁0 h2P₁; obtain ⟨x₂, _, hP₂, hf₂⟩ := h2r P₂ hP₂0 h2P₂
  have hx12 : x₁ ≠ x₂ := fun h => hP₁₂ (by rw [hP₁, hP₂]; subst h; rfl)
  let x₃ := -E₁.a₂ - x₁ - x₂
  have ha₂ : E₁.a₂ = -(x₁ + x₂ + x₃) := by dsimp [x₃]; ring
  have ha₄ : E₁.a₄ = x₁ * x₂ + x₂ * x₃ + x₃ * x₁ := by
    have hq := (mul_eq_zero.mp (show (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + E₁.a₂ * (x₁ + x₂) + E₁.a₄) = 0 by
      linear_combination hf₁ - hf₂)).resolve_left (sub_ne_zero.mpr hx12)
    linear_combination hq - (x₁ + x₂) * ha₂
  have ha₆ : E₁.a₆ = -(x₁ * x₂ * x₃) := by linear_combination hf₁ - x₁ ^ 2 * ha₂ - x₁ * ha₄
  have hΔ : (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) ≠ 0 := fun h0 =>
    isUnit_iff_ne_zero.mp ((isElliptic_iff E₁).mp hE₁) (by
      rw [show E₁.Δ = 16 * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) ^ 2 by
        simp only [Δ, b₂, b₄, b₆, b₈, ha₁, ha₃, ha₂, ha₄, ha₆]; ring, h0]; ring)
  have hshift : ∀ r a₁ a₂ : ℚ, x₁ + x₂ + x₃ = a₁ + r + a₂ →
      x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = a₁ * r + r * a₂ + a₂ * a₁ → x₁ * x₂ * x₃ = a₁ * r * a₂ →
      (a₁ - r) * (a₂ - r) < 0 → ∃ (C : VariableChange ℚ) (a b : ℚ), b < 0 ∧ C • E = sc a b :=
    fun r a₁ a₂ hs hp2 hp3 hlt => ⟨⟨1, r, 0, 0⟩ * C₁, -(a₁ - r + (a₂ - r)), (a₁ - r) * (a₂ - r), hlt, by
      rw [mul_smul]; change (⟨1, r, 0, 0⟩ : VariableChange ℚ) • E₁ = _
      ext <;> simp only [variableChange_def, inv_one, Units.val_one, ha₁, ha₃, ha₂, ha₄, ha₆, hs, hp2, hp3] <;> ring⟩
  by_cases h1 : (x₂ - x₁) * (x₃ - x₁) < 0
  · exact hshift x₁ x₂ x₃ (by ring) (by ring) (by ring) h1
  · by_cases h2 : (x₁ - x₂) * (x₃ - x₂) < 0
    · exact hshift x₂ x₁ x₃ (by ring) (by ring) (by ring) h2
    · exact hshift x₃ x₁ x₂ (by ring) (by ring) (by ring) (by
        have hpos : 0 < ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) ^ 2 := sq_pos_of_ne_zero hΔ
        have hprod : ((x₂ - x₁) * (x₃ - x₁)) * ((x₁ - x₂) * (x₃ - x₂)) * ((x₁ - x₃) * (x₂ - x₃)) =
            -((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) ^ 2 := by ring
        nlinarith [mul_nonneg (not_lt.mp h1) (not_lt.mp h2)])

lemma not_full_of_neg {a b : ℚ} (hb : b < 0) :
    ¬ ∃ x y : (sc (-2 * a) (a ^ 2 - 4 * b)).Point, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0 := by
  rintro ⟨P, Q, hP0, hQ0, hPQ, h2P, h2Q⟩
  cases P with | zero => exact hP0 rfl | some x₁ y₁ h₁ =>
  cases Q with | zero => exact hQ0 rfl | some x₂ y₂ h₂ =>
  have hy1 : y₁ = 0 := by rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq, sc_negY] at h2P; linarith
  have hy2 : y₂ = 0 := by rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq, sc_negY] at h2Q; linarith
  subst hy1 hy2
  have hx1 : x₁ = 0 := (mul_eq_zero.mp (show x₁ * ((x₁ - a) ^ 2 - 4 * b) = 0 by
    have := (sc_eq (-2 * a) (a ^ 2 - 4 * b) x₁ 0).mp h₁.1; linarith)).resolve_right (by nlinarith)
  have hx2 : x₂ = 0 := (mul_eq_zero.mp (show x₂ * ((x₂ - a) ^ 2 - 4 * b) = 0 by
    have := (sc_eq (-2 * a) (a ^ 2 - 4 * b) x₂ 0).mp h₂.1; linarith)).resolve_right (by nlinarith)
  subst hx1 hx2; exact hPQ rfl

noncomputable def pCast [DecidableEq AC] {W₁ W₂ : Affine AC} (h : W₁ = W₂) : W₁.Point →+ W₂.Point := by
  subst h; exact AddMonoidHom.id _

lemma pCast_some [DecidableEq AC] {W₁ W₂ : Affine AC} (h : W₁ = W₂) {x y : AC} (hn : W₁.Nonsingular x y) :
    pCast h (.some x y hn) = .some x y (h ▸ hn) := by subst h; rfl

lemma pCast_inv [DecidableEq AC] {W₁ W₂ : Affine AC} (h : W₁ = W₂) (P : W₁.Point) :
    pCast h.symm (pCast h P) = P := by subst h; rfl

lemma sc_bc (a b : ℚ) : (sc a b)⁄AC = sc (algebraMap ℚ AC a) (algebraMap ℚ AC b) := by
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma iso_gal [DecidableEq AC] (a b : ℚ) (hb : algebraMap ℚ AC b ≠ 0)
    (hd : algebraMap ℚ AC a ^ 2 - 4 * algebraMap ℚ AC b ≠ 0)
    (h1 : (sc a b)⁄AC = sc (algebraMap ℚ AC a) (algebraMap ℚ AC b))
    (h2 : (sc (-2 * a) (a ^ 2 - 4 * b))⁄AC = sc (-2 * algebraMap ℚ AC a) (algebraMap ℚ AC a ^ 2 - 4 * algebraMap ℚ AC b))
    (σ : Gℚ) (P : ((sc a b)⁄AC).Point) :
    pCast h2.symm (isoHom _ _ hb hd (pCast h1 (Point.map σ.toAlgHom P))) =
      Point.map σ.toAlgHom (pCast h2.symm (isoHom _ _ hb hd (pCast h1 P))) := by
  cases P with
  | zero =>
    change pCast h2.symm (isoHom _ _ hb hd (pCast h1 (Point.map σ.toAlgHom 0))) =
      Point.map σ.toAlgHom (pCast h2.symm (isoHom _ _ hb hd (pCast h1 0)))
    simp only [map_zero]
  | some x y h =>
    simp only [Point.map_some, pCast_some, isoHom_apply]
    by_cases hx : x = 0
    · subst hx; simp only [isoFun, map_zero, dite_true, map_zero]
    · have hσx : σ.toAlgHom x ≠ 0 := fun h0 => hx (σ.toAlgHom.injective (h0.trans (map_zero _).symm))
      simp only [isoFun, dif_neg hσx, dif_neg hx, pCast_some, Point.map_some, Point.some.injEq, iX, iY]
      simp [map_div₀, map_mul, map_sub, map_pow]

theorem exists_two_isogeny_sha :
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (∃ x y : E.Point, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0) →
      ∃ (V : WeierstrassCurve.Affine ℚ) (hV : V.IsElliptic),
        letI := hV
        (¬ ∃ x y : V.Point, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0) ∧
        ∃ (f : E.tateShafarevich →+ V.tateShafarevich)
          (g : V.tateShafarevich →+ E.tateShafarevich),
          ∀ x : E.tateShafarevich, g (f x) = (2 : ℕ) • x := by
  classical
  intro E _ hfull
  obtain ⟨C, a, b, hb, hC⟩ := exists_short_of_full E hfull
  have hb0 : b ≠ 0 := hb.ne; have hd0 : a ^ 2 - 4 * b ≠ 0 := by nlinarith
  let E₀ := sc a b; let V := sc (-2 * a) (a ^ 2 - 4 * b)
  have : E₀.IsElliptic := sc_ell hb0 hd0
  have hV : V.IsElliptic := sc_ell hd0 (by nlinarith)
  refine ⟨V, hV, not_full_of_neg hb, ?_⟩
  have : (E⁄AC).IsElliptic := ⟨by change IsUnit (E.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E.isUnit_Δ.map _⟩
  have : (E₀⁄AC).IsElliptic := ⟨by change IsUnit (E₀.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E₀.isUnit_Δ.map _⟩
  have hCinv : C⁻¹ • E₀ = E := by dsimp only [E₀]; rw [← hC, inv_smul_smul]
  have h1 : C⁻¹.baseChange AC • (E₀⁄AC) = E⁄AC := (WeierstrassCurve.map_variableChange E₀ C⁻¹ _).trans (congrArg (·⁄AC) hCinv)
  have h2 : C.baseChange AC • (E⁄AC) = E₀⁄AC := (WeierstrassCurve.map_variableChange E C _).trans (congrArg (·⁄AC) hC)
  let toE₀ := vcMap (C⁻¹.baseChange AC) h1; let frE₀ := vcMap (C.baseChange AC) h2
  have hfr_to : ∀ P, frE₀ (toE₀ P) = P := fun P => by
    cases P with
    | zero => change frE₀ (toE₀ 0) = 0; rw [map_zero, map_zero]
    | some x y h =>
      dsimp only [toE₀, frE₀]; rw [vcMap_some, vcMap_some, Point.some.injEq]
      let CK := C.baseChange AC
      rw [show C⁻¹.baseChange AC = CK⁻¹ from (VariableChange.mapHom _).map_inv C, VariableChange.inv_def]
      simp only [tx, ty, val_inv_eq_inv_val]; constructor <;> (field_simp [CK.u.ne_zero]; ring)
  let a' := algebraMap ℚ AC a; let b' := algebraMap ℚ AC b
  have hba : b' ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ AC).injective).mpr hb0
  have hda : a' ^ 2 - 4 * b' ≠ 0 := by
    rw [show a' ^ 2 - 4 * b' = algebraMap ℚ AC (a ^ 2 - 4 * b) by simp [a', b']]
    exact (map_ne_zero_iff _ (algebraMap ℚ AC).injective).mpr hd0
  have hbc0 : E₀⁄AC = sc a' b' := sc_bc a b
  have hbcV : V⁄AC = sc (-2 * a') (a' ^ 2 - 4 * b') := by ext <;> simp [V, WeierstrassCurve.baseChange, WeierstrassCurve.map, a', b']
  let φ₀ : (E₀⁄AC).Point →+ (V⁄AC).Point := (pCast hbcV.symm).comp ((isoHom a' b' hba hda).comp (pCast hbc0))
  let ψ₀ : (V⁄AC).Point →+ (E₀⁄AC).Point := (pCast hbc0.symm).comp ((dualIso a' b' hba hda).comp (pCast hbcV))
  have hψ₀_gal : ∀ (σ : Gℚ) (Q : (V⁄AC).Point), ψ₀ (Point.map σ.toAlgHom Q) = Point.map σ.toAlgHom (ψ₀ Q) := fun σ Q => by
    have : (sc a' b').IsElliptic := sc_ell hba hda
    cases Q with
    | zero => change ψ₀ (Point.map σ.toAlgHom 0) = Point.map σ.toAlgHom (ψ₀ 0); rw [map_zero, map_zero, map_zero]
    | some x y h =>
      simp only [ψ₀, dualIso, AddMonoidHom.comp_apply, Point.map_some, pCast_some, isoHom_apply]
      by_cases hx : x = 0
      · subst hx; simp only [isoFun, map_zero, dite_true, map_zero]
      · have hσx : σ.toAlgHom x ≠ 0 := fun h0 => hx (σ.toAlgHom.injective (h0.trans (map_zero _).symm))
        simp only [isoFun, dif_neg hσx, dif_neg hx]
        rw [vcMap_some, vcMap_some, pCast_some, pCast_some, Point.map_some, Point.some.injEq]
        simp [tx, ty, iX, iY, scVC, val_inv_eq_inv_val, Units.val_mk0, map_mul, map_div₀, map_sub, map_pow, map_inv₀, map_ofNat, a', b']
  refine sha_of_isogeny (φ₀.comp toE₀) (frE₀.comp ψ₀) ?_ ?_ ?_
  · intro σ P; simp only [AddMonoidHom.comp_apply]
    rw [vcMap_gal C⁻¹ hCinv σ P]; exact iso_gal a b hba hda hbc0 hbcV σ (toE₀ P)
  · intro σ Q; simp only [AddMonoidHom.comp_apply]; rw [hψ₀_gal, vcMap_gal C hC σ (ψ₀ Q)]
  · intro P; simp only [AddMonoidHom.comp_apply, φ₀, ψ₀]
    rw [pCast_inv hbcV.symm, dualIso_comp, map_add, pCast_inv hbc0, map_add, hfr_to]

end OMA_VeluSha

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3.H1 :=
  OMA_VeluSha.exists_two_isogeny_sha
