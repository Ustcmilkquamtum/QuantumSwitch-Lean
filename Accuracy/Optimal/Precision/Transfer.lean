import Accuracy.Optimal.Precision.Projection
import Accuracy.Optimal.Precision.Channel
import Accuracy.Lower.Frame.Marked
import Accuracy.Lower.Frame.Euclidean

/-!
# Private filters and zero pullbacks

A successful test is applied to the record only. We keep the visible
input arbitrary, including a coherent superposition of tags. The
adjoint of the test on the source side is included in the effective
private transfer. Tests never act on the star sector.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

def after (D : CMatrix (Record k)) (P : Payload k K) : Payload k K :=
  fun u i => D *ᵥ P u i

/-- The change is zero on the star branch. -/
def alter (D : CMatrix (Record k)) (A : Active k K) : Active k K :=
  Sum.elim (fun e => ∑ i : Record k, D e i • A (.inl i)) (fun _ => 0)

/-- The reset label is a spectator. -/
def effective (D : CMatrix (Record k)) : CMatrix (Env k K) :=
  Matrix.of fun x y => if x.1 = y.1 then
      match x.2, y.2 with
      | .inl a, .inl b => D a b
      | _, _ => 0
    else 0

theorem alter_install [NeZero k] [NeZero K] (D : CMatrix (Record k)) (A : Active k K)
    (R : CMatrix (Code k K)) :
    changeRecord (T := Device k K) (effective D) (install A R) =
      install (alter D A) R := by
  funext e
  rcases e with ⟨f,p|p⟩ <;>
    simp [changeRecord, effective, install, alter, Fintype.sum_prod_type,
      Fintype.sum_sum_type, ite_smul, Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul]

theorem alter_emission (D : CMatrix (Record k)) (T : Links k K) (V : Basis k)
    (s : Fin 4) (P : Payload k K) (e : Record k) (y : Port k K) (u : Code k K) :
    (∑ i, D e i * emission T V s P i y u) = emission T V s (after D P) e y u := by
  simp only [emission, after, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem alter_A (G : Geometry k) (O : Angles k K) (V : Basis k)
    (D : CMatrix (Record k)) (e : Record k) :
    alter D (coreA G O V) (.inl e) =
      emission (fun _ => 1) V 0 (after D (payloadA G O)) e := by
  ext y u
  simp only [alter, coreA, Sum.elim_inl, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, darkA, alter_emission]

theorem alter_B (F : Frames k K) (D : CMatrix (Record k)) (e : Record k)
    (y : Port k K) (u : Code k K) :
    alter D (coreB F) (.inl e) y u = coeff u.2.1 *
      emission F.T F.VB 2 (after D (payloadB k K)) e y u := by
  simp only [alter, coreB, Sum.elim_inl, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, darkB, Matrix.of_apply, ← alter_emission, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- A common group on input cannot support an off-diagonal transfer. -/
def Blind (P Q : Payload k K) : Prop :=
  ∀ (a : Tag K) (r c : Bit) (x y i : Fin k),
    overlap (P (a,r,c,x) i) (Q (a,r,c,y) i) = 0

theorem emission_blind (T : Links k K) (V : Basis k) {s : Fin 4}
    (hs : s ≠ 1) {P Q : Payload k K} (hP : Blind P Q) (u v : Code k K) :
    (∑ e, ∑ y, conj (emission T V s P e y u) * emission T V s Q e y v) = 0 := by
  rcases u with ⟨a,r,c,x⟩
  rcases v with ⟨b,t,d,y⟩
  rw [emission_pair]
  simp only [screen_pair T V s hs]
  by_cases ha : a = b
  · subst b
    by_cases hr : r = t
    · subst t
      by_cases hc : c = d
      · subst d
        simp [ite_mul, hP a r c]
      · simp [hc]
    · simp [hr]
  · simp [ha]

def Supported (c : Bit) (v : Record k → ℂ) : Prop :=
  ∀ r : Record k, r.1 ≠ c → v r = 0

theorem move_disjoint {c d : Bit} (h : c ≠ d) (D : CMatrix (Pair k))
    {b : Bit} {u v : Record k → ℂ} (hu : Supported b u) (hv : Supported b v) :
    overlap u (move c d D *ᵥ v) = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  by_cases hr : r.1 = b
  · by_cases hc : b = c
    · subst c
      have hz : (move b d D *ᵥ v) r = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        by_cases ht : t.1 = d
        · rw [hv t (fun he => h (he.symm.trans ht)), mul_zero]
        · simp [move,ht]
      rw [hz,mul_zero]
    · simp [move, Matrix.mulVec, dotProduct, hr,hc]
  · simp [hu r hr]

theorem blind_A (G : Geometry k) (O : Angles k K) {c d : Bit} (h : c ≠ d)
    (D : CMatrix (Pair k)) :
    Blind (payloadA G O) (after (G.Rᴴ * move c d D * G.R) (payloadA G O)) := by
  intro a r b x y i
  rw [after, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, adjoint_pair,
    Matrix.conjTranspose_conjTranspose]
  apply move_disjoint h D (b := b) <;>
    intro t ht <;> simp [payloadA, rotated_recover, ht]

theorem blind_B {c d : Bit} (h : c ≠ d) (D : CMatrix (Pair k)) :
    Blind (payloadB k K) (after (move c d D) (payloadB k K)) := by
  intro a r b x y i
  apply move_disjoint h D (b := b) <;>
    intro t ht <;> simp [payloadB, ket, show ∀ p : Pair k, (b,p) ≠ t from
      fun p he => ht (congrArg Prod.fst he.symm)]

theorem pull_blind_A (G : Geometry k) (O : Angles k K) (V : Basis k)
    {D : CMatrix (Record k)} (h : Blind (payloadA G O) (after D (payloadA G O))) :
    pull (coreA G O V) (alter D (coreA G O V)) = 0 := by
  ext u v
  rw [pull, Fintype.sum_sum_type]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl, alter_A]
  simpa [coreA, darkA, alter] using emission_blind (fun _ => 1) V (s := 0) (by decide) h u v

theorem pull_blind_B (F : Frames k K) {D : CMatrix (Record k)}
    (h : Blind (payloadB k K) (after D (payloadB k K))) :
    pull (coreB F) (alter D (coreB F)) = 0 := by
  ext u v
  have he := emission_blind F.T F.VB (s := 2) (by decide) h u v
  rw [pull, Fintype.sum_sum_type]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl, alter_B]
  simp only [coreB, alter, Sum.elim_inl, Sum.elim_inr, darkB, Matrix.of_apply,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, map_mul]
  rw [← mul_zero (conj (coeff u.2.1) * coeff v.2.1), ← he]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [NeZero k] [NeZero K]

theorem transfer_A_zero (G : Geometry k) (O : Angles k K) (F : Frames k K)
    {c d : Bit} (h : c ≠ d) (D : CMatrix (Pair k)) :
    innerStep (T := Device k K) (boxA G O F)
      (changeRecord (effective (G.Rᴴ * move c d D * G.R)) (boxA G O F)) = 0 := by
  rw [boxA, alter_install]
  exact install_zero _ _ _ _ (pull_blind_A G O _ (blind_A G O h D))

theorem transfer_B_zero (F : Frames k K) {c d : Bit} (h : c ≠ d)
    (D : CMatrix (Pair k)) :
    innerStep (T := Device k K) (boxB F)
      (changeRecord (effective (move c d D)) (boxB F)) = 0 := by
  rw [boxB, alter_install]
  exact install_zero _ _ _ _ (pull_blind_B F (blind_B h D))

omit [NeZero k] [NeZero K] in
/-- The test amplitude is exactly cancelled by the marked scalar. -/
theorem testA_reciprocal (G : Geometry k) (C : Fin K → CMatrix (Pair k))
    (a : Tag K) {δ : ℂ} (hδ : δ ≠ 0) (c d : Bit) (D : CMatrix (Pair k)) :
    (testA G C a δ)ᴴ * ((conj δ * δ)⁻¹ • move c d D) * testA G C a δ =
      G.Rᴴ * move c d ((C (angle a c))ᴴ * D * C (angle a d)) * G.R := by
  rw [Matrix.mul_smul, Matrix.smul_mul, testA_pair,
    inv_smul_smul₀ (mul_ne_zero (by simpa using hδ) hδ)]

open scoped Kronecker

/-- Both orientations of a last A mark have zero pullback even after
projection to the surviving X directions on the output. -/
theorem projected_A_zero (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (C : Fin K → CMatrix (Pair k)) (a : Tag K) {δ : ℂ} (hδ : δ ≠ 0)
    (P : Bit → CMatrix (Fin k)) {c d : Bit} (h : c ≠ d) (X Y : CMatrix (Fin k)) :
    innerStep (T := Device k K) (boxA G O F)
      (changeRecord (effective ((testA G C a δ)ᴴ *
        ((conj δ * δ)⁻¹ • (projX P * move c d (X ⊗ₖ Y) * projX P)) *
          testA G C a δ)) (boxA G O F)) = 0 := by
  rw [compressed_move, testA_reciprocal G C a hδ]
  exact transfer_A_zero G O F h _

end QuantumSwitch.Accuracy.Optimal.Precision
