import Accuracy.Allocation.Physical.Cross

/-! # The erasure effect on all inputs -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T : Register}
    (C : Layout I T) {p : ℝ} {Z : CMatrix (Pair I)}

omit [DecidableEq I] [Nonempty I] in
theorem base_effect (hp : 0 ≤ p) (a : Letter I) :
    (base C p a)ᴴ * base C p a =
      Matrix.single (C.D a.1 a.2.1) (C.D a.1 a.2.1) ((p:ℂ) / Fintype.card I) := by
  ext i j
  have h : (Real.sqrt (p / Fintype.card I):ℂ) * Real.sqrt (p / Fintype.card I) =
      (p:ℂ) / Fintype.card I := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
    simp
  simp only [base,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single_apply,
    apply_ite,star_zero,Complex.star_def,Complex.conj_ofReal,ite_and,ite_mul,
    zero_mul,mul_zero,h]
  by_cases hi : C.D a.1 a.2.1 = i
  · subst i
    by_cases hj : C.D a.1 a.2.1 = j
    · subst j
      simp
    · simp [hj]
  · by_cases hj : C.D a.1 a.2.1 = j
    · subst j
      simp [hi]
    · simp [hi,hj]

open Classical in
def effect (C : Layout I T) (p : ℝ) : CMatrix T :=
  diagonal fun x => if onData C x then (p:ℂ) else 0

theorem erase_effect (hp : 0 ≤ p) (hz : ‖Z‖ ≤ 1/2) :
    ∑ x, (erased C p Z x)ᴴ * erased C p Z x = effect C p := by
  rw [erase_sum C p hz]
  simp only [base_effect C hp]
  ext i j
  by_cases hx : onData C i
  · obtain ⟨c,u,rfl⟩ := hx
    rw [Matrix.sum_apply,Fintype.sum_prod_type,Finset.sum_eq_single c]
    · rw [Fintype.sum_prod_type,Finset.sum_eq_single u]
      · by_cases he : C.D c u = j
        · subst j
          simp [effect,onData_D,nsmul_eq_mul,field]
        · simp [effect,he]
      · intro v _ hv
        simp [data_inj,hv]
      · simp
    · intro d _ hd
      simp [data_inj,hd]
    · simp
  · have hl : ∀ c i', C.D c i' ≠ i := fun c i' he => hx ⟨c,i',he.symm⟩
    by_cases he : i = j
    · subst j
      simp [effect,Matrix.sum_apply,hl,hx]
    · simp [effect,Matrix.sum_apply,hl,he]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem idle_effect (hp : p ≤ 1) :
    (idle C p)ᴴ * idle C p + effect C p = 1 := by
  unfold idle effect
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hd : onData C i
    · have h : (Real.sqrt (1-p):ℂ) * Real.sqrt (1-p) = 1-(p:ℂ) := by
        rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by linarith)]; simp
      simp [hd,h]
    · simp [hd]
  · simp [hij]

theorem normalized (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2) :
    ∑ x, (kraus C p Z x)ᴴ * kraus C p Z x = 1 := by
  rw [Fintype.sum_option]
  simp only [kraus,erase_effect C hp hz,idle_effect C hp']

def channel {U : Type} [Fintype U] (K : U → CMatrix T) (h : ∑ i, (K i)ᴴ * K i = 1) :
    Channel T T where
  map := MatrixMap.ofKraus K
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  mapsPositive := MatrixMap.ofKraus_mapsPositive _
  tracePreserving := MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one _
    (by simpa [MatrixMap.krausAdjoint] using h)

end QuantumSwitch.Accuracy.Allocation.Physical
