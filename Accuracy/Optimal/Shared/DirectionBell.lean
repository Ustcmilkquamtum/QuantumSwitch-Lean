import Accuracy.Optimal.Shared.ReadoutTrace
import Accuracy.Optimal.Shared.Split

/-!
# Compression of a Bell sum into a finite directional readout

The coefficient here is for unnormalized Bell pairs. With k target
coordinates and normalized Bell pairs, dividing by k gives k+n/k.
-/

open Matrix QIT
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Lower Moments ColumnSite

def DirectionBell {T X : Type} [Fintype T] [Fintype X] [DecidableEq X]
    (M : CMatrix (T × X)) (a : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (K : Ω → CMatrix X) (v : Ω → T → ℂ),
    (∀ j, weight (v j) = 1) ∧ (∑ j, (K j)ᴴ * K j = 1) ∧
      M ≤ a • ∑ j, ray (v j) ⊗ₖ ((K j)ᴴ * K j)

theorem direction_bell (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (n : ℕ) :
    DirectionBell (aligned T n) ((Fintype.card T : ℝ)^2 + n) := by
  obtain ⟨F⟩ := rowRule_exists (T × T) (n+1)
  obtain ⟨D,v,hd,hu,he⟩ := readout_kernel F
  obtain ⟨K,hk,hs⟩ := normalized_kraus (by positivity) D hd (readout_trace D v hu he)
  refine ⟨_,inferInstance,K,v,hu,hk,?_⟩
  rw [Finset.smul_sum]
  simp only [← kronecker_smul,hs,he]
  exact le_add_of_nonneg_left (smul_nonneg (by positivity) zero_le_one)

variable {T X : Type} [Fintype T] [Fintype X] [DecidableEq X]
  {M : CMatrix (T × X)} {a : ℝ}

theorem DirectionBell.spectator (h : DirectionBell M a) (D : Type)
    [Fintype D] [DecidableEq D] :
    DirectionBell (join3 M (1 : CMatrix D)) a := by
  obtain ⟨Ω,_,K,v,hv,hk,he⟩ := h
  refine ⟨Ω,inferInstance,fun j => K j ⊗ₖ (1 : CMatrix D),v,hv,?_,?_⟩
  · simp only [conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    have h' : ∑ j, ((K j)ᴴ * K j) ⊗ₖ (1 : CMatrix D) =
        (∑ j, (K j)ᴴ * K j) ⊗ₖ (1 : CMatrix D) := by
      ext
      simp [Matrix.sum_apply,Finset.sum_mul]
    rw [h',hk,Matrix.one_kronecker_one]
  · refine (join3_mono he (zero_le_one : (0:CMatrix D) ≤ 1)).trans_eq ?_
    rw [join3_smul,← join3_sum]
    simp only [conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ext
    simp only [join3_entry,Matrix.kroneckerMap_apply,mul_assoc]

theorem DirectionBell.reindex {Y : Type} [Fintype Y] [DecidableEq Y]
    (h : DirectionBell M a) (e : Y ≃ X) :
    let f := (Equiv.refl T).prodCongr e
    DirectionBell (M.submatrix f f) a := by
  intro f
  obtain ⟨Ω,_,K,v,hv,hk,he⟩ := h
  refine ⟨Ω,inferInstance,fun j => (K j).submatrix e e,v,hv,?_,?_⟩
  · simp only [conjTranspose_submatrix,submatrix_mul_equiv]
    rw [← Matrix.submatrix_one_equiv e,← hk]
    ext
    simp only [Matrix.sum_apply,submatrix_apply]
  · have hh : M.submatrix f f ≤
        (a • ∑ j, ray (v j) ⊗ₖ ((K j)ᴴ * K j)).submatrix f f :=
      Matrix.le_iff.mpr ((Matrix.le_iff.mp he).submatrix f)
    refine hh.trans_eq ?_
    ext ⟨i,u⟩ ⟨j,w⟩
    simp only [Matrix.smul_apply,Matrix.sum_apply,conjTranspose_submatrix,
      submatrix_mul_equiv,Matrix.kroneckerMap_apply,submatrix_apply,f,
      Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply]

omit [Fintype T] in
theorem split_site {q : ℕ} [DecidableEq T] (s : Finset (Fin q)) (i : Fin s.card)
    (A : CMatrix T) (u v : Words q T) :
    atSite (inside s i) A u v =
      atSite i A (split T s u).1 (split T s v).1 *
        (1 : CMatrix (Words (q-s.card) T)) (split T s u).2 (split T s v).2 := by
  let F := fun t : Fin q => if t = inside s i then A else 1
  have hi : F ∘ inside s = fun j => if j = i then A else 1 := by
    funext j
    simp [F]
  have ho : F ∘ outside s = fun _ => 1 := by
    funext j
    have h : outside s j ≠ inside s i := by
      intro he
      exact outside_notMem s j (he.symm ▸ inside_mem s i)
    simp [F,h]
  have he := congrArg (fun M => M (split T s u) (split T s v)) (split_tensor s F)
  rw [submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,hi,ho,
    Words.tensor_one,Matrix.kroneckerMap_apply] at he
  exact he

theorem direction_bell_subset (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    {q : ℕ} (s : Finset (Fin q)) :
    DirectionBell (∑ i ∈ s, Score.port (1 : CMatrix T) i)
      ((Fintype.card T : ℝ)^2 + s.card) := by
  let f := (Equiv.refl T).prodCongr (split T s)
  let M := join3 (aligned T s.card) (1 : CMatrix (Words (q-s.card) T))
  have hr : DirectionBell (M.submatrix f f) ((Fintype.card T : ℝ)^2 + s.card) :=
    ((direction_bell T s.card).spectator (Words (q-s.card) T)).reindex (split T s)
  have he : ∑ i ∈ s, Score.port (1 : CMatrix T) i = M.submatrix f f := by
    ext ⟨x,u⟩ ⟨y,v⟩
    rw [Matrix.sum_apply,← sum_inside,submatrix_apply]
    simp only [port_entry,M,join3_entry,f,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,
      aligned,Matrix.of_apply,collectiveOp,Matrix.sum_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => split_site s i _ u v
  rwa [he]

end QuantumSwitch.Accuracy.Optimal.Shared
