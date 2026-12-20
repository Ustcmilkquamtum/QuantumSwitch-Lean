import QuantumSwitch.Stinespring.Applications.Learning.Provider

/-!
# Change of basis labels for Choi rank and the ideal switch
-/

namespace QuantumSwitch.Learning

open QIT Matrix Wires

noncomputable section

variable {T D I : Type} [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D] [Fintype I]
  (e : T ≃ D) (A B : Channel T T)

def relabel : Channel D D :=
  (Channel.reindex e).comp (A.comp (Channel.reindex e.symm))

theorem relabel_map (X : CMatrix D) :
    (relabel e A).map X = (A.map (X.submatrix e e)).submatrix e.symm e.symm := by
  rw [relabel,Wires.comp_map,Wires.comp_map,reindex_map,reindex_map,Equiv.symm_symm]

omit [DecidableEq T] [DecidableEq D] in
theorem reindex_sandwich (K L : CMatrix T) (X : CMatrix D) :
    (K.submatrix e.symm e.symm * X * (L.submatrix e.symm e.symm)ᴴ) =
      (K * X.submatrix e e * Lᴴ).submatrix e.symm e.symm := by
  rw [Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul_equiv _ _ _ e.symm _,
    ← Matrix.submatrix_mul_equiv _ _ _ e.symm _]
  simp

theorem relabel_kraus {K : I → CMatrix T} (h : A.map = MatrixMap.ofKraus K) :
    (relabel e A).map = MatrixMap.ofKraus (fun i => (K i).submatrix e.symm e.symm) := by
  apply LinearMap.ext
  intro X
  rw [relabel_map,h]
  ext x y
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,reindex_sandwich,
    Matrix.submatrix_apply,Matrix.sum_apply]

theorem relabel_choi :
    MatrixMap.choi (relabel e A).map = (MatrixMap.choi A.map).submatrix
      (Equiv.prodCongr e.symm e.symm) (Equiv.prodCongr e.symm e.symm) := by
  rw [relabel_kraus e A A.map_eq_ofKraus,A.map_eq_ofKraus,MatrixMap.choi_ofKraus,
    MatrixMap.choi_ofKraus]
  ext x y
  simp only [Matrix.sum_apply,Matrix.submatrix_apply,Matrix.vecMulVec_apply]
  rfl

theorem relabel_rank :
    (MatrixMap.choi (relabel e A).map).rank = (MatrixMap.choi A.map).rank := by
  rw [relabel_choi,Matrix.rank_submatrix]

omit [DecidableEq T] [DecidableEq D] in
theorem relabel_op (K L : CMatrix T) :
    switchOp (K.submatrix e.symm e.symm) (L.submatrix e.symm e.symm) =
      (switchOp K L).submatrix (Equiv.prodCongr (Equiv.refl _) e.symm)
        (Equiv.prodCongr (Equiv.refl _) e.symm) := by
  ext ⟨c,x⟩ ⟨d,y⟩
  rw [switchOp_apply,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  exact (switchOp_apply K L c d (e.symm x) (e.symm y)).symm

theorem relabel_switch :
    relabel (Equiv.prodCongr (Equiv.refl (Fin 2)) e) (qSwitch A B) =
      qSwitch (relabel e A) (relabel e B) := by
  apply channel_eq_of_map_eq
  rw [relabel_kraus _ _ (qSwitch_map_eq_ofKraus A B A.map_eq_ofKraus B.map_eq_ofKraus),
    qSwitch_map_eq_ofKraus _ _ (relabel_kraus e A A.map_eq_ofKraus)
      (relabel_kraus e B B.map_eq_ofKraus)]
  simp only [relabel_op]
  rfl

theorem relabel_inverse : relabel e.symm (relabel e A) = A := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  simp [relabel_map]

end

end QuantumSwitch.Learning
