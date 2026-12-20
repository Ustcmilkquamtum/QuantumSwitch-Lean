import QuantumSwitch.Stinespring.Visibility.Experiment

/-!
# The environment coherence before taking either trace
-/

namespace QuantumSwitch.Visibility

open QIT Matrix Wires

noncomputable section

variable {T E : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]

theorem environment_cross (φ : PureVector T) (u v : PureVector E) (X : CMatrix (Fin 2 × T))
    (x y d e : T) (i j k l : E) :
    (joint φ u v).map X ((0,x),i,d,k) ((1,y),j,e,l) =
      X (0,x) (1,y) * φ.state.matrix d e *
        Matrix.vecMulVec (u.prod v).amp (star (v.prod u).amp) (i,k) (j,l) := by
  have hId {R : Type} [Fintype R] [DecidableEq R] (Y : CMatrix (T × R)) :
      ((Channel.idChannel T).prod (Channel.idChannel R)).map Y = Y := by
    ext ⟨p,a⟩ ⟨q,b⟩
    rw [prod_id_entry,idChannel_map]
    rfl
  simp only [joint,ABA.intervene,ABA.afterB,ABA.beforeB,Wires.comp_map,hId,prepared,
    reindex_map,Matrix.submatrix_apply,ABA.exchange,ABA.restore,ABA.routeEarly,
    ABA.routeBeforeB,ABA.routeAfterB,Equiv.coe_fn_symm_mk,ite_true,show (1 : Fin 2) ≠ 0 by decide,
    ite_false,prod_id_entry,append_entry,block,Matrix.vecMulVec_apply,Pi.star_apply,
    PureVector.prod_amp,PureVector.state_matrix_apply,star_mul]
  ring

end

end QuantumSwitch.Visibility
