import Accuracy.Allocation.Factorial.Marked

/-! # Extracting the factorial moments of the private histories used at the cut -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Factorial

open Matrix QIT Score Physical Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] {T : Register} {M N : ℕ} {H : History}
    (Q : SlotsMap I T H) {U : Type} [Fintype U] (K : U → CMatrix T) (b : Color) (x : T)

theorem slot_trace :
    (MatrixMap.ofKraus (slotKraus Q K) (Matrix.single (b,x) (b,x) 1)).trace.re =
      ∑ j, ∑ i, mass (raw Q j (K i) b x) := by
  simp only [MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,Matrix.trace_sum,
    Complex.re_sum,unit_trace,slotKraus,mass_abs,raw,Matrix.of_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype U] in
theorem raw_power (M : ℕ) {t : ℝ} (ht : 0 ≤ t) (j : H.J) (i : U) :
    mass (raw (scaleMap M 1 (Real.sqrt (1+t)) Q) j (K i) b x) =
      (1+t)^(H.m j) * mass (raw Q j (K i) b x) := by
  have he : raw (scaleMap M 1 (Real.sqrt (1+t)) Q) j (K i) b x =
      (Real.sqrt (1+t):ℂ)^H.m j • raw Q j (K i) b x := by
    ext; simp [raw,scaleMap]
  have hx : ‖(Real.sqrt (1+t):ℂ)^H.m j‖^2 = (1+t)^H.m j := by
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by positivity)]
  rw [he,mass_abs,mass_abs,Finset.mul_sum]
  simp only [Matrix.smul_apply,norm_smul,mul_pow,hx]

variable [DecidableEq I] {C : Layout I T} {c : SwitchCircuit T M N}
    {p : ℝ} {G : Tracks I T} (Z : CMatrix (Pair I))

theorem history_series (hG : Expansion C p c G) (t : ℝ) (ht : 0 ≤ t) :
    ∑ j, (1+t)^((archive G).m j) *
      (∑ i, mass (raw (record G Z) j (K i) b x)) =
      ∑ S ∈ (univ : Finset (Fin M)).powerset, t^S.card *
        marked C c Z (MatrixMap.ofKraus K) (Matrix.single (b,x) (b,x) 1) p S := by
  rw [← marked_series _ _ _ _ _ _ ht,← hG.operators,slot_trace]
  simp only [raw_power _ _ _ _ _ ht,Finset.mul_sum]

variable [Nonempty I]

theorem history_factorial (hG : Expansion C p c G)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2)
    (hK : (MatrixMap.ofKraus K).IsTracePreserving) (l : ℕ) :
    ∑ j, (((archive G).m j).choose l:ℝ) *
      (∑ i, mass (raw (record G Z) j (K i) b x)) ≤
        (M.choose l:ℝ) * ((N:ℝ)*p^l) := by
  let ρ : CMatrix T.controlled := Matrix.single (b,x) (b,x) 1
  have hρ : ρ.PosSemidef := by
    simpa [ρ,Matrix.conjTranspose_single] using Matrix.posSemidef_self_mul_conjTranspose ρ
  have h₁ : ρ.trace = 1 := Matrix.trace_single_eq_same _ _
  exact factorial_bound (m := (archive G).m) (history_series K b x Z hG)
    (marked_le C c Z _ ρ hp hp' hz (MatrixMap.ofKraus_completelyPositive K) hK hρ h₁) l

theorem history_square (hG : Expansion C p c G)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2)
    (hK : (MatrixMap.ofKraus K).IsTracePreserving) {n : ℝ} (hn : 1 ≤ n) (hm : M*p ≤ n) :
    ∑ j, (1 + ((archive G).m j:ℝ)/n)^2 *
      (∑ i, mass (raw (record G Z) j (K i) b x)) ≤ 5*(N:ℝ) :=
  square_bound (Nat.cast_nonneg N) hp hn hm (history_factorial K b x Z hG hp hp' hz hK)

end QuantumSwitch.Accuracy.Allocation.Factorial
