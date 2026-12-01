import OMAStatements.S_mo_361305

/- Original proof and first-solve credit: ivillar, PR16685.
Uniform product functoriality replaces the explicit convergence argument
for pairing; the incumbent postcomposition framework is retained. -/

open Topology

theorem OMA.solution : type_of% @OMA.S_mo_361305.main := by
  intro X Y _ _ _ _
  let : UniformSpace Y := IsTopologicalGroup.rightUniformSpace Y
  have pair : Continuous (fun p : C(X, Y) × C(X, Y) => p.1.prodMk p.2) := by
    rw [ContinuousMap.continuous_iff_continuous_uniformOnFun]
    have e := (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
      (α := X) (β := Y)).isInducing.continuous
    exact UniformOnFun.uniformEquivProdArrow.symm.continuous.comp (e.prodMap e)
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · exact (ContinuousMap.continuous_postcomp
      (⟨_, continuous_mul⟩ : C(Y × Y, Y))).comp pair
  · exact ContinuousMap.continuous_postcomp (⟨_, continuous_inv⟩ : C(Y, Y))
