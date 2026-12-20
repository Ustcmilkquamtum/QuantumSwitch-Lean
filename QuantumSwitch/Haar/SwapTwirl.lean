import QuantumSwitch.Haar.Orders
import QuantumSwitch.Haar.Pairing

/-!
# A matrix-unit identity for the two-copy Haar average

Right differentiation, followed by summation over a contracted column,
gives the two equations for the two-copy average. This avoids assuming a
decomposition of the commutant of the unitary group.
-/

open QIT Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]

theorem order1_norm (W V : StiefelArray K R) : ‖order1 W V‖ = ‖order0 V W‖ := by
  have he : order1 W V * (order1 W V)ᴴ = order0 V W * (order0 V W)ᴴ := by
    ext a b
    exact (Equiv.prodComm R R).sum_comp
      (fun p => order0 V W a p * (order0 V W)ᴴ p b)
  have hn (A : Bundle K R) : ‖A * Aᴴ‖ = ‖A‖^2 := by
    simpa only [Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose,sq] using
      Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
  have h := congrArg norm he
  rw [hn,hn] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

namespace Swap

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

def mon (x y a b : E) (U : Frame E) : ℂ := U.val x a * U.val y b

theorem regular (x y a b : E) : Regular (mon x y a b) :=
  (Regular.entry x a).mul (Regular.entry y b)

def δ (i j : E) : ℂ := if i = j then 1 else 0

omit [Nonempty E] [Fintype E] in
@[simp] theorem delta_conj (i j : E) : conj (δ i j) = δ i j := by
  unfold δ
  split <;> simp

omit [Nonempty E] [Fintype E] in
@[simp] theorem delta_self (i : E) : δ i i = 1 := ite_eq_left rfl

theorem d_mon (i j x y a b : E) :
    D i j (mon x y a b) =
      fun U => δ j a * mon x y i b U + δ j b * mon x y a i U := by
  unfold mon
  rw [D_mul i j (Regular.entry x a) (Regular.entry y b)]
  funext U
  by_cases ha : j = a <;> by_cases hb : j = b <;> simp [δ,ha,hb]

theorem right (i j z t c d : E) {f : Frame E → ℂ} (hf : Continuous f) :
    pairing f (D i j (mon z t c d)) =
      δ j c * pairing f (mon z t i d) + δ j d * pairing f (mon z t c i) := by
  rw [d_mon,pairing_add (g := fun U => δ j c * mon z t i d U)
    (r := fun U => δ j d * mon z t c i U) hf (continuous_const.mul (regular z t i d).continuous)
    (continuous_const.mul (regular z t c i).continuous),pairing_mul,pairing_mul]

theorem relation (i j x y z t a b c d : E) :
    δ i a * pairing (mon x y j b) (mon z t c d) +
      δ i b * pairing (mon x y a j) (mon z t c d) =
    δ j c * pairing (mon x y a b) (mon z t i d) +
      δ j d * pairing (mon x y a b) (mon z t c i) := by
  rw [← right i j z t c d (regular x y a b).continuous,
    pairing_D i j (regular x y a b) (regular z t c d),
    ← pairing_swap (mon z t c d) (D j i (mon x y a b)),right _ _ _ _ _ _ (regular z t c d).continuous]
  simp only [map_add,map_mul,pairing_swap,delta_conj]

omit [Nonempty E] in
theorem row (x z : E) (U : Frame E) :
    ∑ i, conj (U.val x i) * U.val z i = δ x z := by
  have h := congrArg (fun M : CMatrix E => M z x)
    (show U.val * U.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.property)
  simpa [Matrix.mul_apply,Matrix.one_apply,δ,eq_comm,mul_comm] using h

def singlePair (y t b d : E) : ℂ :=
  pairing (fun U => U.val y b) (fun U => U.val t d)

theorem direct (x y z t b d : E) :
    ∑ i, pairing (mon x y i b) (mon z t i d) = δ x z * singlePair y t b d := by
  unfold singlePair pairing
  have hi (i : E) : Integrable (fun U => conj (mon x y i b U) * mon z t i d U)
      unitaryHaarMeasure := integrable
    ((regular x y i b).continuous.star.mul (regular z t i d).continuous)
  rw [← integral_finsetSum _ (fun i _ => hi i),
    ← integral_const_mul]
  congr 1
  funext U
  rw [← row x z U,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mon,map_mul]
  ring

theorem crossed (x y z t b c : E) :
    ∑ i, pairing (mon x y i b) (mon z t c i) = δ x t * singlePair y z b c := by
  rw [← direct x y t z b c]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext U
  exact mul_comm _ _

theorem contracted (a b c d x y z t : E) :
    (Fintype.card E : ℂ) * pairing (mon x y a b) (mon z t c d) +
      pairing (mon x y b a) (mon z t c d) =
    δ a c * (δ x z * singlePair y t b d) + δ a d * (δ x t * singlePair y z b c) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => relation i a x y z t i b c d)
  simp only [delta_self,one_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.mul_sum,direct,crossed] at h
  simpa [δ,ite_mul] using h

theorem single_sum (b d : E) : ∑ y, singlePair y y b d = δ b d := by
  unfold singlePair pairing
  have hi (i : E) : Integrable (fun U : Frame E => conj (U.val i b) * U.val i d)
      unitaryHaarMeasure := integrable
    ((Regular.entry i b).continuous.star.mul (Regular.entry i d).continuous)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have h (U : Frame E) : ∑ i, conj (U.val i b) * U.val i d = δ b d := by
    have he := congrArg (fun M : CMatrix E => M b d)
      (show U.valᴴ * U.val = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property)
    simpa [Matrix.mul_apply,Matrix.one_apply,δ] using he
  simp [h]

end Swap
end QuantumSwitch.Haar
