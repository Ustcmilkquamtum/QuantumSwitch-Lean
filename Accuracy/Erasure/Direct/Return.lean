import Accuracy.Erasure.Direct.Stage
import Accuracy.Erasure.Direct.Reset
import Accuracy.Cut.Return
import Accuracy.Cut.Measurements

/-!
# Purified paths at the first return

A branch fixes the observed outcomes and the times of the erasures.
The indices inside the erasure spaces remain coherent in each block.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Circuit Cut

open Score

variable {T E H : Register} {Z I : Type} [Fintype I] [DecidableEq I]

def split (G : Z → Matrix ((T × E) × H) T ℂ) (P : Matrix T I ℂ) :
    Sheet I Z T (E × H) :=
  sheet fun z => (G z * P).submatrix (Equiv.prodAssoc T E H).symm id

omit [Fintype I] [DecidableEq I] in
theorem split_hidden (G : Z → Matrix ((T × E) × H) T ℂ) (P : Matrix T I ℂ) :
    hidden (split (T := T) (E := E) (H := H) G P) =
      hidden_general (fun z => G z * P) := by
  rw [split, ← hidden_general_sheet]
  ext x y
  simp only [hidden_general, Matrix.of_apply, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_apply, id_eq]

variable [Fintype Z]

omit [DecidableEq I] in
theorem split_trace (G : Z → Matrix ((T × E) × H) T ℂ) (P : Matrix T I ℂ) :
    (hidden (split (T := T) (E := E) (H := H) G P)).trace =
      (MatrixMap.ofKraus G (P * Pᴴ)).trace := by
  rw [split_hidden]
  conv_lhs =>
    simp only [hidden_general, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro z _
  change ((G z * P)ᴴ * (G z * P)).trace = (G z * (P * Pᴴ) * (G z)ᴴ).trace
  rw [Matrix.trace_mul_comm, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

def resume (G : Z → Matrix ((T × E) × H) T ℂ) (L : Channel (T × H) (T × E)) :
    MatrixMap (T × T) ((T × E) × (T × E)) :=
  (suffix (T := T) (W := T.tensor E) (H := H) L).map.comp (extend T (MatrixMap.ofKraus G))

variable {J : Register} {S : Type} [DecidableEq S] {Ω : Finset S}
  {c : Provider (homPorts S T) T (T.tensor E) T Ω}
  (D : J → Stage T (T.tensor E) T)

abbrev Hist := Σ j, (D j).before.masks.basis

abbrev mem (u : Hist D) := (D u.1).memory

def path (u : Hist D) : Path T T ((T.tensor E).tensor (mem D u)) :=
  (D u.1).before.path u.2

def records (V : ReferenceIsometry I T) (e x₀ : T) (K L : CMatrix I) :
    View I T (fun u => E.tensor (mem D u)) (fun u => (path D u).m) :=
  fun u => split (T := T) (E := E) (H := mem D u)
    ((path D u).eval (resetTrial V e x₀ K L)) (bell V)

theorem degree (hd : Stages c J D) (u : Hist D) : (path D u).q ≤ Ω.card :=
  le_trans (Nat.le_add_left _ _) (((D u.1).before.mask_degree u.2).trans (hd.le _))

theorem polynomial (V : ReferenceIsometry I T) (e x₀ : T) :
    Polynomial (records D V e x₀) (fun u => (path D u).q) := by
  intro u i a
  simp only [records, split, sheet, Matrix.of_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    id_eq]
  apply span_sum
  intro t
  exact span_mul (homogeneous V e x₀ (path D u) _ t) _

omit [DecidableEq I] in
theorem actual (hd : Stages c J D) (F : Trial T I) (A : Channel T T) (hf : A.map = F.run) :
    (use c A).map =
      ∑ u : Hist D, resume (T := T) (E := E) (H := mem D u)
        ((path D u).eval F) ((D u.1).later A) := by
  rw [hd.total, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [Stage.run, hf, Prefix.expand, extend_sum]
  apply LinearMap.ext
  intro ρ
  rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  rfl

theorem weight (hd : Stages c J D) (V : ReferenceIsometry I T) (e x₀ : T)
    (K L : CMatrix I) (A : Channel T T) (hf : A.map = (resetTrial V e x₀ K L).run) :
    ∑ u, (hidden (records D V e x₀ K L u)).trace = (bell V * (bell V)ᴴ).trace := by
  rw [← hd.trace A, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [hf, Prefix.expand, LinearMap.sum_apply, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun _ _ => split_trace (T := T) (E := E) (H := (D j).memory) _ _

theorem count (hd : Stages c J D) (V : ReferenceIsometry I T) (e x₀ : T)
    (K L : CMatrix I) (A : Channel T T) (hf : A.map = (resetTrial V e x₀ K L).run)
    {b : ℝ} (hb : 0 ≤ b) (hr : Rare (T := T) (resetTrial V e x₀ K L).erased b) :
    ∑ u, (path D u).m * (hidden (records D V e x₀ K L u)).trace.re ≤
      (Ω.card : ℝ) * b * (bell V * (bell V)ᴴ).trace.re := by
  refine le_trans (le_of_eq ?_) (hd.count A _ b hb hr _ (posSemidef_self_mul_conjTranspose _))
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [hf, Prefix.count, LinearMap.sum_apply, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [records, split_trace, LinearMap.smul_apply, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
  simp [path, Path.operation]
  exact Or.inl rfl

end QuantumSwitch.Accuracy.Erasure.Direct
