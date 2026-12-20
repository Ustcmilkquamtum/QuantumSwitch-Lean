import QuantumSwitch.Stinespring.ABA
import QuantumSwitch.Channels.WireMaps

/-!
# Visibility of the controlled environment exchange

With identity system channels, the two isometries need only append pure
vectors. We compute the full off-diagonal block of the physical circuit,
allowing the early and late environment states to differ.
-/

namespace QuantumSwitch.Visibility

open QIT Matrix Wires

noncomputable section

variable {T E : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]

def append (T : Type) [Fintype T] [DecidableEq T] (u : PureVector E) :
    Channel T (T × E) := Channel.ofReferenceIsometry (appendPure T u)

theorem append_entry (u : PureVector E) (X : CMatrix T) (x y : T) (i j : E) :
    (append T u).map X (x,i) (y,j) = X x y * u.state.matrix i j := by
  change MatrixMap.ofReferenceIsometry (appendPure T u) X (x,i) (y,j) = _
  rw [MatrixMap.ofReferenceIsometry_apply]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, PureVector.state_matrix_apply,
    apply_ite, mul_comm, mul_left_comm, mul_assoc]

theorem realizes_identity (T : Type) [Fintype T] [DecidableEq T] (u : PureVector E) :
    (appendPure T u).outputChannel = Channel.idChannel T := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  ext x y
  rw [idChannel_map]
  change (∑ i, (append T u).map X (x,i) (y,i)) = X x y
  simp_rw [append_entry]
  rw [← Finset.mul_sum]
  exact (congrArg (X x y * ·) u.state.trace_eq_one).trans (mul_one _)

/-- Trace of |u,v⟩⟨v,u| in the 01 control block. -/
def visibility (u v : PureVector E) : ℂ :=
  (Matrix.vecMulVec (u.prod v).amp (star (v.prod u).amp)).trace

theorem visibility_expand (u v : PureVector E) :
    visibility u v = ∑ i, ∑ k, u.state.matrix i k * v.state.matrix k i := by
  rw [visibility, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, PureVector.prod_amp,
    PureVector.state_matrix_apply, star_mul]
  ring

theorem visibility_overlap (u v : PureVector E) :
    visibility u v = ((‖∑ i, star (u.amp i) * v.amp i‖ ^ 2 : ℝ) : ℂ) := by
  rw [visibility_expand, Complex.sq_norm, ← Complex.mul_conj]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, PureVector.state_matrix_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [← Complex.star_def, star_mul, star_star]
  ring

theorem visibility_self (u : PureVector E) : visibility u u = 1 := by
  rw [visibility_overlap]
  have h : ∑ i, star (u.amp i) * u.amp i = 1 := by
    simpa only [mul_comm] using amp_normalized u
  rw [h]
  simp

/-- Figure S2(b), with independent inputs for the two dilation slots and
the ordinary B call filled by the identity channel. -/
def joint (φ : PureVector T) (u v : PureVector E) :
    Channel (Fin 2 × T) ((Fin 2 × T) × (E × (T × E))) :=
  (Channel.reindex (ABA.exchange T E)).comp
    ((Channel.reindex (ABA.restore T E)).comp
      (((append T v).prod (Channel.idChannel ((Fin 2 × T) × E))).comp
        ((ABA.intervene E (Channel.idChannel T)).comp
          (((append T u).prod (Channel.idChannel (Fin 2 × T))).comp (ABA.prepare φ)))))

theorem prepared (φ : PureVector T) (X : CMatrix (Fin 2 × T)) :
    (ABA.prepare φ).map X =
      (Channel.reindex (ABA.routeEarly T)).map ((append (Fin 2 × T) φ).map X) := by
  change MatrixMap.ofReferenceIsometry (ABA.prepareIso φ) X =
    MatrixMap.ofReferenceIsometry (ReferenceIsometry.ofEquiv (ABA.routeEarly T))
      (MatrixMap.ofReferenceIsometry (appendPure _ φ) X)
  simp only [MatrixMap.ofReferenceIsometry_apply, ABA.prepareIso, ReferenceIsometry.comp,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem id_mem {R : Type} [Fintype R] [DecidableEq R] (X : CMatrix (T × R)) :
    ((Channel.idChannel T).prod (Channel.idChannel R)).map X = X := by
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [prod_id_entry, idChannel_map]
  rfl

theorem joint_cross (φ : PureVector T) (u v : PureVector E) (X : CMatrix (Fin 2 × T))
    (x y d : T) (i k : E) :
    (joint φ u v).map X ((0,x),i,d,k) ((1,y),i,d,k) =
      X (0,x) (1,y) * φ.state.matrix d d * (u.state.matrix i k * v.state.matrix k i) := by
  simp only [joint, ABA.intervene, ABA.afterB, ABA.beforeB, Wires.comp_map, id_mem, prepared,
    reindex_map, Matrix.submatrix_apply, ABA.exchange, ABA.restore, ABA.routeEarly,
    ABA.routeBeforeB, ABA.routeAfterB, Equiv.coe_fn_symm_mk, ite_true, show (1 : Fin 2) ≠ 0 by decide,
    ite_false, prod_id_entry, append_entry, block]
  ring

theorem interference (φ : PureVector T) (u v : PureVector E) (X : CMatrix (Fin 2 × T))
    (x y : T) :
    partialTraceB ((joint φ u v).map X) (0,x) (1,y) =
      X (0,x) (1,y) * visibility u v := by
  change (∑ p : E × (T × E), (joint φ u v).map X ((0,x),p) ((1,y),p)) = _
  rw [Fintype.sum_prod_type, visibility_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [joint_cross]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h : ∑ d, φ.state.matrix d d = 1 := φ.state.trace_eq_one
  rw [h, mul_one]

end

end QuantumSwitch.Visibility
