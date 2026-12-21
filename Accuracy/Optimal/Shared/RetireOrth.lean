import Accuracy.Optimal.Shared.Sites
import Accuracy.Optimal.Shared.RetireRows

/-! # The remaining helpers are orthogonal to the retired direction -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Young

variable {T : Type} [Fintype T] [DecidableEq T] {n R : ℕ}

theorem removeRow_pullback_tensor (s : Finset (Fin n)) (v : T → ℂ)
    (A : Fin n → CMatrix T) :
    (removeRow s v)ᴴ * Words.tensor (A ∘ outside s) * removeRow s v =
      Words.tensor (fun i => if i ∈ s then ray v else A i) := by
  ext x y
  rw [removeRow_entry,Words.tensor_entry,Words.tensor_entry,← Finset.prod_mul_prod_compl s]
  have he :
      (∏ i ∈ s, (if i ∈ s then ray v else A i) (x i) (y i)) =
        (∏ i ∈ s, v (x i)) * ∏ i ∈ s, star (v (y i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_left hi]; rfl
  have hf :
      (∏ i ∈ sᶜ, (if i ∈ s then ray v else A i) (x i) (y i)) =
        (∏ i, (A ∘ outside s) i ((x ∘ outside s) i) ((y ∘ outside s) i)) := by
    rw [← prod_outside]
    exact Finset.prod_congr rfl fun i _ => by rw [ite_eq_right (outside_notMem s i)]; rfl
  rw [he,hf,mul_right_comm]
  rfl

theorem removeRow_pullback_site (s : Finset (Fin n)) (v : T → ℂ)
    (i : Fin (n-s.card)) :
    (removeRow s v)ᴴ * masked {i} (ray v) * removeRow s v =
      masked (insert (outside s i) s) (ray v) := by
  let A (j : Fin n) := if j = outside s i then ray v else (1 : CMatrix T)
  have he : masked {i} (ray v) = Words.tensor (A ∘ outside s) := by
    unfold masked
    congr 1
    funext j
    simp only [Finset.mem_singleton,Function.comp_apply,A,(outside s).injective.eq_iff]
  rw [he,removeRow_pullback_tensor,masked]
  congr 1
  funext j
  by_cases hj : j ∈ s <;> simp [hj,A]

theorem removeRow_site_zero {s : Finset (Fin n)} (hs : s.card = R) (v : T → ℂ)
    {ξ : Words n T → ℂ} (hx : rowCut T n R *ᵥ ξ = ξ)
    (i : Fin (n-s.card)) :
    masked {i} (ray v) *ᵥ (removeRow s v *ᵥ ξ) = 0 := by
  apply (masked_pos {i} (ray_nonneg v)).posSemidef.dotProduct_mulVec_zero_iff.mp
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
    removeRow_pullback_site,← removeRow_effect,
    ← mulVec_mulVec,← removeRow_sym (insert (outside s i) s) v,← mulVec_mulVec]
  have he : (insert (outside s i) s).card = R+1 := by
    rw [Finset.card_insert_of_notMem (outside_notMem s i),hs]
  rw [rowCut_fixed_iff_sym_zero.mp hx _ he,mulVec_zero,mulVec_zero,dotProduct_zero]

theorem masked_insert (s : Finset (Fin n)) {i : Fin n} (hi : i ∉ s) (A : CMatrix T) :
    masked (insert i s) A = masked {i} A * masked s A := by
  unfold masked
  rw [Words.tensor_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp [hi]
  · simp [hj]

omit [Fintype T] in
theorem masked_single_sub (i : Fin n) (A : CMatrix T) (b : ℝ) :
    masked {i} (1 - b • A) = 1 - b • masked {i} A := by
  ext x y
  have he (B : CMatrix T) : masked {i} B x y =
      B (x i) (y i) * (if ∀ t, t ≠ i → x t = y t then 1 else 0) := by
    simpa only [masked,Finset.mem_singleton,atSite] using atSite_entry i B x y
  rw [Matrix.sub_apply,Matrix.smul_apply,← masked_one {i} (T := T),he,he,he,
    Matrix.sub_apply,Matrix.smul_apply,sub_mul,smul_mul_assoc]

theorem wordPower_fixed_of_sites (A : CMatrix T) (b : ℝ)
    {ξ : Words n T → ℂ} (h : ∀ i : Fin n, masked {i} A *ᵥ ξ = 0) :
    wordPower n (1 - b • A) *ᵥ ξ = ξ := by
  have hh (s : Finset (Fin n)) : masked s (1 - b • A) *ᵥ ξ = ξ := by
    induction s using Finset.induction_on with
    | empty => simp [masked,Words.tensor_one]
    | @insert i s hi ih =>
      rw [masked_insert s hi,← mulVec_mulVec,ih,masked_single_sub,sub_mulVec,one_mulVec,
        smul_mulVec,h i,smul_zero,sub_zero]
  simpa only [masked,Finset.mem_univ,ite_true,wordPower] using hh Finset.univ

theorem removeRow_orthogonal {s : Finset (Fin n)} (hs : s.card = R) (v : T → ℂ)
    {ξ : Words n T → ℂ} (hx : rowCut T n R *ᵥ ξ = ξ) (b : ℝ) :
    wordPower (n-s.card) (1 - b • ray v) *ᵥ (removeRow s v *ᵥ ξ) = removeRow s v *ᵥ ξ :=
  wordPower_fixed_of_sites (ray v) b (removeRow_site_zero hs v hx)

end QuantumSwitch.Accuracy.Optimal.Shared
