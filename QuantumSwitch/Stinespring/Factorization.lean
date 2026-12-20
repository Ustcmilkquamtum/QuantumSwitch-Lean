import QuantumSwitch.Channels.Switch
import QuantumSwitch.Stinespring.Routing

/-!
# ABA factorization with a common dilation

The operators below follow the wire order of Figure S2(b) of the supplement.
There is one operator for each Kraus label of the intervening call. No labels
are measured in the two isometry calls. The two chronological labels are
retained until the environment exchange.

Source: arXiv:2611.10615v5, Supplemental Material S3.B, and Accuracy Note,
Eq. (4).
-/

namespace QuantumSwitch.ABA

open QIT Matrix
open QuantumSwitch.Wires

noncomputable section

universe u v w

variable {T : Type u} {E : Type v}
variable [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]

/-- Column of the preparation map. -/
theorem prepareIso_apply (φ : PureVector T) (c c' : Fin 2) (x d t : T) :
    (prepareIso φ).matrix (x,c,d) (c',t) =
      if c = c' then
        if c = 0 then (if x = t then φ.amp d else 0)
        else (if d = t then φ.amp x else 0)
      else 0 := by
  change ((ReferenceIsometry.ofEquiv (routeEarly T)).matrix *
    (appendPure (Fin 2 × T) φ).matrix) (x,c,d) (c',t) = _
  rw [rewire_mul_apply]
  by_cases h : c = c'
  · subst c'
    by_cases hc : c = 0 <;> simp [routeEarly, hc]
  · by_cases hc : c = 0
    · subst c
      simp [routeEarly, h]
    · simp [routeEarly, hc, h]

variable (φ : PureVector T) (V : ReferenceIsometry T (T × E)) (b : CMatrix T)

/-- The output of the first dilation call before the middle routing. -/
def early : Matrix ((T × E) × (Fin 2 × T)) (Fin 2 × T) ℂ :=
  keep (Fin 2 × T) V.matrix * (prepareIso φ).matrix

/-- Just before the unique call to B. -/
def preB : Matrix (T × ((Fin 2 × T) × E)) (Fin 2 × T) ℂ :=
  (ReferenceIsometry.ofEquiv (routeBeforeB T E)).matrix * early φ V

/-- Just after the Kraus operator b of B. -/
def postB : Matrix (T × ((Fin 2 × T) × E)) (Fin 2 × T) ℂ :=
  keep ((Fin 2 × T) × E) b * preB φ V

/-- Input to the second dilation call. -/
def toLate : Matrix (T × ((Fin 2 × T) × E)) (Fin 2 × T) ℂ :=
  (ReferenceIsometry.ofEquiv (routeAfterB T E)).matrix * postB φ V b

/-- The output of the second dilation call before the final data routing. -/
def late : Matrix ((T × E) × ((Fin 2 × T) × E)) (Fin 2 × T) ℂ :=
  keep ((Fin 2 × T) × E) V.matrix * toLate φ V b

/-- Joint amplitude before the exchange. The environment labels are in
chronological order. -/
def preExchange : Matrix ((Fin 2 × T) × (E × (T × E))) (Fin 2 × T) ℂ :=
  (ReferenceIsometry.ofEquiv (restore T E)).matrix * late φ V b

/-- Joint amplitude after the exchange, before discarding any wire. -/
def postExchange : Matrix ((Fin 2 × T) × (E × (T × E))) (Fin 2 × T) ℂ :=
  (ReferenceIsometry.ofEquiv (exchange T E)).matrix * preExchange φ V b

theorem early_apply (c c' : Fin 2) (x d t : T) (i : E) :
    early φ V ((x,i),c,d) (c',t) =
      if c = c' then
        if c = 0 then V.matrix (x,i) t * φ.amp d
        else (if d = t then V.matrix.mulVec φ.amp (x,i) else 0)
      else 0 := by
  rw [early, keep_mul_apply]
  by_cases h : c = c'
  · subst c'
    by_cases hc : c = 0
    · simp [prepareIso_apply, hc, mul_ite]
    · by_cases hd : d = t <;> simp [prepareIso_apply, hc, hd, Matrix.mulVec, dotProduct]
  · simp [prepareIso_apply, h]

theorem preB_apply (c c' : Fin 2) (x d t : T) (i : E) :
    preB φ V (x,(c,d),i) (c',t) =
      if c = c' then
        if c = 0 then V.matrix (x,i) t * φ.amp d
        else (if x = t then V.matrix.mulVec φ.amp (d,i) else 0)
      else 0 := by
  rw [preB, rewire_mul_apply]
  by_cases hc : c = 0 <;> simp [routeBeforeB, early_apply, hc]

theorem postB_apply (c c' : Fin 2) (x d t : T) (i : E) :
    postB φ V b (x,(c,d),i) (c',t) =
      if c = c' then
        if c = 0 then (b * slice V.matrix i) x t * φ.amp d
        else b x t * V.matrix.mulVec φ.amp (d,i)
      else 0 := by
  rw [postB, keep_mul_apply]
  by_cases h : c = c'
  · subst c'
    by_cases hc : c = 0
    · simp [preB_apply, hc, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · simp [preB_apply, hc, mul_ite]
  · simp [preB_apply, h]

theorem toLate_apply (c c' : Fin 2) (z x t : T) (i : E) :
    toLate φ V b (z,(c,x),i) (c',t) =
      if c = c' then
        if c = 0 then (b * slice V.matrix i) x t * φ.amp z
        else b z t * V.matrix.mulVec φ.amp (x,i)
      else 0 := by
  rw [toLate, rewire_mul_apply]
  by_cases hc : c = 0 <;> simp [routeAfterB, postB_apply, hc]

theorem late_apply (c c' : Fin 2) (z x t : T) (i k : E) :
    late φ V b ((z,k),(c,x),i) (c',t) =
      if c = c' then
        if c = 0 then (b * slice V.matrix i) x t * V.matrix.mulVec φ.amp (z,k)
        else (slice V.matrix k * b) z t * V.matrix.mulVec φ.amp (x,i)
      else 0 := by
  rw [late, keep_mul_apply]
  by_cases h : c = c'
  · subst c'
    by_cases hc : c = 0
    · simp only [toLate_apply, hc, ite_true, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · simp [toLate_apply, hc, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  · simp [toLate_apply, h]

/-- Before the exchange the two branches refer to different physical records. -/
theorem preExchange_apply (c c' : Fin 2) (x d t : T) (i k : E) :
    preExchange φ V b ((c,x),i,d,k) (c',t) =
      if c = c' then
        if c = 0 then (b * slice V.matrix i) x t * V.matrix.mulVec φ.amp (d,k)
        else (slice V.matrix k * b) x t * V.matrix.mulVec φ.amp (d,i)
      else 0 := by
  rw [preExchange, rewire_mul_apply]
  by_cases hc : c = 0 <;> simp [restore, late_apply, hc]

/-- Relabeling i and k on the 1 branch produces a single target label i.
This is the factorization in S3.B as an equality of operators. -/
theorem factor :
    postExchange φ V b =
      withFactor (fun i => switchOp (slice V.matrix i) b) (V.matrix.mulVec φ.amp) := by
  ext ⟨⟨c,x⟩,i,d,k⟩ ⟨c',t⟩
  rw [postExchange, rewire_mul_apply]
  by_cases hc : c = 0 <;> simp [exchange, preExchange_apply, hc, ite_mul]

/-- The same factorization on inputs entangled with an arbitrary reference. -/
theorem factor_with_reference {R : Type w} [Fintype R] [DecidableEq R]
    (ψ : ((Fin 2 × T) × R) → ℂ) (c : Fin 2) (x d : T) (i k : E) (r : R) :
    (keep R (postExchange φ V b)).mulVec ψ (((c,x),i,d,k),r) =
      (keep R (switchOp (slice V.matrix i) b)).mulVec ψ ((c,x),r) *
        V.matrix.mulVec φ.amp (d,k) := by
  rw [factor, keep_mulVec_apply, keep_mulVec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [withFactor_apply]
  exact mul_right_comm _ _ _

end

end QuantumSwitch.ABA
