import Accuracy.Erasure.Direct.Purification
import Accuracy.Erasure.Direct.Pair
import Accuracy.Erasure.Late

/-!
# Private records of a provider at the first return

The dummy assignment leaves the Bell half on an untouched user wire.
After tracing the entire suffix, its reference therefore factors out.
The negative control test bounds the first assignment by the original
constant eight, including arbitrary outcome-dependent residual memories.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Circuit Cut

open Wires Score

variable {I X Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {T E : Register}

theorem extend_family [Fintype Z] (G : Z → Matrix X T ℂ) :
    extend T (MatrixMap.ofKraus G) = MatrixMap.ofKraus (fun z => keep T (G z)) := by
  apply LinearMap.ext
  intro ρ
  ext ⟨x,t⟩ ⟨y,u⟩
  rw [extend_apply]
  simp only [MatrixMap.ofKraus, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    keep_sandwich_apply]
  rfl

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
theorem send_hidden (G : Z → Matrix X T ℂ) (P : Matrix T I ℂ) (t : T) :
    hidden_general (fun z => keep T (G z) * send P t) =
      hidden_general (fun z => G z * P) := by
  have h (z : Z) (x : X) (u : T) (i : I) :
      (keep T (G z) * send P t) (x,u) i = if u = t then (G z * P) x i else 0 := by
    rw [keep_mul_apply]
    by_cases hu : u = t <;> simp [send, hu, Matrix.mul_apply]
  ext ⟨i,z⟩ ⟨j,w⟩
  unfold hidden_general
  simp only [Matrix.of_apply, Matrix.mul_apply (M := ((keep T (G w) * send P t)ᴴ)),
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, h]
  rw [Matrix.mul_apply (M := ((G w * P)ᴴ))]
  simp [apply_ite]

theorem hold_hidden (G : Z → Matrix X T ℂ) (V : ReferenceIsometry I T) (t : T) :
    ∃ ρ : CMatrix Z, hidden_general (fun z => keep T (G z) * hold (bell V) t) =
      mixed I ⊗ₖ ρ := by
  let L : Matrix Z X ℂ := Matrix.of fun z x => G z x t
  refine ⟨L * Lᴴ, ?_⟩
  have h : sheet (fun z => keep T (G z) * hold (bell V) t) =
      ((bell V)ᵀ ⊗ₖ L).submatrix id (Equiv.prodComm X T) := by
    ext ⟨i,z⟩ ⟨x,u⟩
    change (keep T (G z) * hold (bell V) t) (x,u) i = (bell V) u i * G z x t
    rw [keep_mul_apply]
    simp [hold, mul_ite, mul_comm]
  rw [hidden_general_sheet, Cut.hidden, h, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  simpa using delayed V L (1 : CMatrix (T × X)) (by simp)

variable [Nonempty I] {J : Type} [Fintype J] {R C : J → Type}
  [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
  [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)]
  {A : Channel T T} {μ : DilationLaw A E} {ε : ℝ}
  {Γ : Channel (T × T) ((T × E) × (T × E))}

/-- Data-first return, dephased only by the classical history. -/
theorem private_bound (hs : JointErrorAt μ (wait (T.tensor E) T) Γ ε)
    (V : ReferenceIsometry I T) (t : T)
    (L : ∀ j, Channel (C j × T) ((T × E) × (T × E)))
    (G : ∀ j, R j → Matrix (C j) T ℂ)
    (hf : Γ.map = ∑ j, (L j).map.comp (extend T (MatrixMap.ofKraus (G j)))) :
    ∑ j, traceNorm (decouple (hidden_general (fun z => G j z * bell V))) ≤
      8 * Real.sqrt ε := by
  let Y := (T × E) × (T × E)
  let P := send (bell V) t
  let Q := hold (bell V) t
  let e := Equiv.prodComm (T × E) (T × E)
  let G' := fun j z => keep T (G j z)
  choose K hk using fun j =>
    MatrixMap.exists_kraus_of_choi_psd (L j).map (L j).completelyPositive
  have ht (j : J) : ∑ k, (K j k)ᴴ * K j k = 1 := by
    have ht : MatrixMap.IsTracePreserving (MatrixMap.ofKraus (K j)) := by
      rw [← hk]
      exact (L j).tracePreserving
    simpa [MatrixMap.krausAdjoint] using MatrixMap.krausAdjoint_one_of_tracePreserving _ ht
  have ha : Γ.map = MatrixMap.ofKraus (assemble K G') := by
    rw [hf, assembled]
    simp only [hk, extend_family, G']
  have hp : mass P = 1 := (send_mass _ _).trans (bell_mass V)
  have hq : mass Q = 1 := (hold_mass _ _).trans (bell_mass V)
  have hm := test_bound hs _ (tag_mass P Q hp hq) (good_negative e)
    (b := 0) (fun v => timing_ideal v.iso (bell V) t)
  rw [ha, arm_probability, Complex.zero_re, sub_zero] at hm
  have hF := (arm_mass _ P (Equiv.refl Y) Γ ha).trans hp
  have hG := (arm_mass _ Q e Γ ha).trans hq
  have hI (j : J) : ∃ ρ : CMatrix (R j),
      arm (assemble K G') Q e j * (arm (assemble K G') Q e j)ᴴ = mixed I ⊗ₖ ρ := by
    rw [arm_hidden K G' ht Q e j]
    exact hold_hidden (G j) V t
  have hh := late _ _ hF hG hI (le_trans (le_abs_self _) hm)
  refine le_trans (le_of_eq ?_) hh
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [arm_hidden K G' ht P (Equiv.refl Y) j]
  exact congrArg (fun M => traceNorm (decouple M)) (send_hidden (G j) (bell V) t).symm

end QuantumSwitch.Accuracy.Erasure.Direct
