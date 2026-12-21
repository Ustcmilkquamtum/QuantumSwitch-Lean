import Accuracy.Optimal.Precision.BeamChange

/-!
# Elementary changes and their mixed inner products on the input code
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

abbrev every (K : ℕ) := fun _ : Tag K => True

def flashA (G : Geometry k) (O : Angles k K) (V : Basis k)
    (c d : Bit) (p : Pair k) : Active k K :=
  Sum.elim (flash (fun _ => 1) V 0 (payloadA G O) (every K) 1 c d p) (fun _ => 0)

def flashB (F : Frames k K) (P : Payload k K)
    (a : Tag K → Prop) [DecidablePred a] (b c d : Bit) (p : Pair k) : Active k K :=
  Sum.elim (fun e => coeff b • flash F.T F.VB 2 P a b c d p e) (fun _ => 0)

def rise (F : Frames k K) (c d : Bit) (p : Pair k) : Active k K :=
  Sum.elim (fun _ => 0) (fun _ => Matrix.of fun y u =>
    if u.2.1 = 1 ∧ u.2.2 = (d,p.2) then bell 2 * axis u.1 3 F.U c p.1 y else 0)

def boost (b c d : Bit) (M : Tag K → CMatrix (Fin k)) : CMatrix (Code k K) :=
  Matrix.of fun u v => if u.1 = v.1 ∧ u.2.1 = b ∧ v.2.1 = b ∧ atGroup u = c ∧ atGroup v = d
    then M u.1 u.2.2.2 v.2.2.2 else 0

def energy (G : Geometry k) (O : Angles k K) (c d : Bit) (p : Pair k) (a : Tag K) :
    CMatrix (Fin k) :=
  Matrix.of fun x y => (k:ℂ)⁻¹ * overlap
    (rotated G (O (angle a c)) c (x,p.1)) (rotated G (O (angle a d)) d (y,p.2))

theorem energy_forward (G : Geometry k) (O : Angles k K) (p : Pair k) (a : Tag K)
    (x y : Fin k) :
    energy G O 0 1 p a x y = (k:ℂ)⁻¹ * linkMetric G O a (x,p.1) (y,p.2) := by
  rw [energy,Matrix.of_apply,angle_zero,angle_one,rotated_cross]

theorem energy_reverse (G : Geometry k) (O : Angles k K) (p : Pair k) (a : Tag K)
    (c d : Bit) : energy G O d c p.swap a = (energy G O c d p a)ᴴ := by
  ext x y
  simp only [energy,Prod.fst_swap,Prod.snd_swap,Matrix.of_apply,Matrix.conjTranspose_apply,
    Complex.star_def,map_mul,map_inv₀,map_natCast]
  exact congrArg ((k:ℂ)⁻¹ * ·) (overlap_flip _ _)

theorem flashA_pull (G : Geometry k) (O : Angles k K) (V : Basis k)
    (c d : Bit) (p : Pair k) :
    pull (coreA G O V) (flashA G O V c d p) = boost 1 c d (energy G O c d p) := by
  ext ⟨a,s,i,x⟩ ⟨b,t,j,y⟩
  rw [pull,Fintype.sum_sum_type]
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,coreA,flashA,Sum.elim_inl,Sum.elim_inr,Matrix.zero_apply,mul_zero,
    Finset.sum_const_zero,add_zero,darkA,flash_pull _ _ (show (0:Fin 4) ≠ 1 by decide)]
  simp only [focus,atGroup,every,true_and,boost,Matrix.of_apply]
  split_ifs with h g g'
  · rcases h with ⟨⟨hs,hj⟩,ha,ht,hi⟩
    subst a; subst s; subst t; subst i; subst j
    simp [payloadA,xy,energy]
  all_goals grind

theorem flashB_pull (F : Frames k K) (P : Payload k K)
    (a : Tag K → Prop) [DecidablePred a] (b c d : Bit) (p : Pair k)
    (u v : Code k K) :
    pull (coreB F) (flashB F P a b c d p) u v =
      conj (coeff u.2.1) * coeff b *
      (if focus a b d v ∧ u.1 = v.1 ∧ u.2.1 = b ∧ atGroup u = c then
        (k:ℂ)⁻¹ * overlap (payloadB k K u p.1) (P v p.2) else 0) := by
  rw [← flash_pull F.T F.VB (s := 2) (by decide)]
  rw [pull,Fintype.sum_sum_type]
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,coreB,flashB,Sum.elim_inl,Sum.elim_inr,Matrix.zero_apply,mul_zero,
    Finset.sum_const_zero,add_zero,darkB,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    map_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem alter_flashB (F : Frames k K) (P : Payload k K)
    (a : Tag K → Prop) [DecidablePred a] (b c d : Bit) (p : Pair k)
    (D : CMatrix (Record k)) :
    alter D (flashB F P a b c d p) = flashB F (after D P) a b c d p := by
  funext e
  cases e with
  | inr _ => rfl
  | inl i =>
    ext y u
    simp only [alter,flashB,Sum.elim_inl,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      ← flash_alter,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end QuantumSwitch.Accuracy.Optimal.Precision
