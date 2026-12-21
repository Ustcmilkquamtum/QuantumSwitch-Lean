import Accuracy.Optimal.Precision.RowNorm

/-! # Orthogonality of the full row of visible derivatives -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

namespace RowNorm

theorem orthogonal {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    [DecidableEq I] [DecidableEq X] (A : I → Matrix Y X ℂ)
    (p : X → Prop) [DecidablePred p] (b : ℂ)
    (h : ∀ i j x y, ((A i)ᴴ * A j) x y =
      if i = j ∧ x = y ∧ p x then conj b * b else 0) :
    RowNorm (‖b‖^2) A := by
  intro v
  let M := rowOf A
  have hm (u r : I × X) : overlap (fun z => M z u) (fun z => M z r) =
      if u = r ∧ p u.2 then conj b * b else 0 := by
    rcases u with ⟨i,x⟩
    rcases r with ⟨j,y⟩
    change ((A i)ᴴ * A j) x y = _
    rw [h]
    simp [and_assoc]
  have he : M *ᵥ v = ∑ i, v i • (fun z => M z i) := by
    funext y
    simp [Matrix.mulVec,dotProduct,mul_comm]
  rw [he,weight_sum]
  · rw [weight,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [weight_scale,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have e := hm i i
    rw [overlap_self] at e
    apply_fun Complex.re at e
    rw [Complex.ofReal_re] at e
    rw [e]
    split
    · rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    · simp
  · intro i _ j _ hij
    simp only [overlap_smul_left,overlap_smul_right,hm,hij,false_and,ite_false,mul_zero]

end RowNorm

def JointNormal (P : Payload k K) : Prop :=
  ∀ (a : Tag K) (r c : Bit) (x y i j : Fin k),
    overlap (P (a,r,c,x) i) (P (a,r,c,y) j) = if x = y ∧ i = j then 1 else 0

theorem xy_both (r : Bit) (x y i j : Fin k) :
    xy r x i = xy r y j ↔ x = y ∧ i = j := by
  by_cases h : r = 0 <;> simp [xy,h,and_comm]

theorem joint_A (G : Geometry k) (O : Angles k K) : JointNormal (payloadA G O) := by
  intro a r c x y i j
  simp only [payloadA, rotated_same,xy_both]

theorem joint_B (k K : ℕ) : JointNormal (payloadB k K) := by
  intro a r c x y i j
  simp [payloadB,xy_both]

theorem simple_columns {X Y : Type} [Fintype X] [Fintype Y]
    (B : ℂ) (x u : X → ℂ) (y v : Y → ℂ) :
    (∑ j, ∑ i, conj (B * (x i * y j)) * (B * (u i * v j))) =
      conj B * B * overlap x u * overlap y v := by
  rw [overlap,overlap,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simp only [map_mul]; ring

theorem flash_columns (T : Links k K) (V : Basis k) (s : Fin 4)
    {P : Payload k K} (h : JointNormal P)
    (a : Tag K → Prop) [DecidablePred a] (b c d : Bit) (i j : Pair k) (u v : Code k K) :
    (∑ e, ∑ y, conj (flash T V s P a b c d i e y u) *
      flash T V s P a b c d j e y v) =
      if i = j ∧ u = v ∧ focus a b d u then conj (bell k) * bell k else 0 := by
  by_cases hu : focus a b d u
  · by_cases hv : focus a b d v
    · simp only [flash,Matrix.of_apply,hu,hv,ite_true,and_true,simple_columns]
      by_cases ht : u.1 = v.1
      · rcases u with ⟨g,r,p,x⟩
        rcases v with ⟨g',r',p',y⟩
        obtain ⟨_,hr,hp⟩ := hu
        obtain ⟨_,hr',hp'⟩ := hv
        change g = g' at ht
        change b = r at hr
        change b = r' at hr'
        change d = p at hp
        change d = p' at hp'
        subst g' r r' p p'
        rw [axis_same,h]
        rcases i with ⟨i,z⟩
        rcases j with ⟨j,w⟩
        simp only [Prod.mk.injEq,true_and]
        split_ifs <;> simp <;> grind
      · have hn : u ≠ v := fun he => ht (congrArg Prod.fst he)
        simp [axis_diff_tag ht,hn]
    · have hn : u ≠ v := fun he => hv (he ▸ hu)
      simp [flash,hv,hn]
  · simp [flash,hu]

theorem flash_row (T : Links k K) (V : Basis k) (s : Fin 4)
    {P : Payload k K} (h : JointNormal P)
    (a : Tag K → Prop) [DecidablePred a] (b c d : Bit) :
    RowNorm ((k:ℝ)⁻¹) (fun i => Iso.expose (flash T V s P a b c d i)) := by
  rw [← bell_norm_sq]
  apply RowNorm.orthogonal _ (focus a b d)
  intro i j x y
  rw [Iso.expose_gram]
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
  exact flash_columns T V s h a b c d i j x y

end QuantumSwitch.Accuracy.Optimal.Precision
