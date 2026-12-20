import QuantumSwitch.Stinespring.Factorization

/-!
# The ordinary ABA wiring of Figure S2(a)

The early and late A gates are ordinary channels. The memory contains the
control and one data wire. In particular, no Kraus register is available to
the wiring. This gives Eq. (ordinary) in Supplemental Material S3.A.
-/

namespace QuantumSwitch.OrdinaryABA

open QIT Matrix QuantumSwitch.Wires

noncomputable section

universe u v w x y

variable (T : Type u)

/-- Choose which of the two data wires enters the next query. -/
def route (e : Fin 2) : (T × (Fin 2 × T)) ≃ T × (Fin 2 × T) where
  toFun
    | (x,c,d) => if c = e then (d,c,x) else (x,c,d)
  invFun
    | (x,c,d) => if c = e then (d,c,x) else (x,c,d)
  left_inv := by
    rintro ⟨x,c,d⟩
    by_cases h : c = e <;> simp [h]
  right_inv := by
    rintro ⟨x,c,d⟩
    by_cases h : c = e <;> simp [h]

def restore : (T × (Fin 2 × T)) ≃ (Fin 2 × T) × T where
  toFun
    | (z,c,t) => if c = 0 then ((c,t),z) else ((c,z),t)
  invFun
    | ((c,t),d) => if c = 0 then (d,c,t) else (t,c,d)
  left_inv := by
    rintro ⟨x,c,d⟩
    by_cases h : c = 0 <;> simp [h]
  right_inv := by
    rintro ⟨⟨c,t⟩,d⟩
    by_cases h : c = 0 <;> simp [h]

variable {T} [Fintype T] [DecidableEq T] (φ : PureVector T)

/-- The auxiliary D has not yet been discarded. -/
def joint (A B : Channel T T) : Channel (Fin 2 × T) ((Fin 2 × T) × T) :=
  (Channel.reindex (restore T)).comp
    ((A.prod (Channel.idChannel (Fin 2 × T))).comp
      ((Channel.reindex (route T 0)).comp
        ((B.prod (Channel.idChannel (Fin 2 × T))).comp
          ((Channel.reindex (route T 1)).comp
            ((A.prod (Channel.idChannel (Fin 2 × T))).comp (ABA.prepare φ))))))

def circuit (A B : Channel T T) : Channel (Fin 2 × T) (Fin 2 × T) :=
  (Channel.traceOutRight (Fin 2 × T) T).comp (joint φ A B)

variable (a b a' : CMatrix T)

def early : Matrix (T × (Fin 2 × T)) (Fin 2 × T) ℂ :=
  keep (Fin 2 × T) a * (ABA.prepareIso φ).matrix

def preB : Matrix (T × (Fin 2 × T)) (Fin 2 × T) ℂ :=
  (ReferenceIsometry.ofEquiv (route T 1)).matrix * early φ a

def postB : Matrix (T × (Fin 2 × T)) (Fin 2 × T) ℂ :=
  keep (Fin 2 × T) b * preB φ a

def toLate : Matrix (T × (Fin 2 × T)) (Fin 2 × T) ℂ :=
  (ReferenceIsometry.ofEquiv (route T 0)).matrix * postB φ a b

def late : Matrix (T × (Fin 2 × T)) (Fin 2 × T) ℂ :=
  keep (Fin 2 × T) a' * toLate φ a b

/-- The chronological labels of these operators are i, j, k. -/
def kraus : Matrix ((Fin 2 × T) × T) (Fin 2 × T) ℂ :=
  (ReferenceIsometry.ofEquiv (restore T)).matrix * late φ a b a'

theorem early_apply (c c' : Fin 2) (x d t : T) :
    early φ a (x,c,d) (c',t) =
      if c = c' then
        if c = 0 then a x t * φ.amp d
        else (if d = t then a.mulVec φ.amp x else 0)
      else 0 := by
  rw [early, keep_mul_apply]
  by_cases h : c = c'
  · subst c'
    by_cases hc : c = 0
    · simp [ABA.prepareIso_apply, hc, mul_ite]
    · by_cases hd : d = t <;> simp [ABA.prepareIso_apply, hc, hd, Matrix.mulVec, dotProduct]
  · simp [ABA.prepareIso_apply, h]

theorem preB_apply (c c' : Fin 2) (x d t : T) :
    preB φ a (x,c,d) (c',t) =
      if c = c' then
        if c = 0 then a x t * φ.amp d
        else (if x = t then a.mulVec φ.amp d else 0)
      else 0 := by
  rw [preB, rewire_mul_apply]
  fin_cases c <;> simp [route, early_apply]

theorem postB_apply (c c' : Fin 2) (x d t : T) :
    postB φ a b (x,c,d) (c',t) =
      if c = c' then
        if c = 0 then (b * a) x t * φ.amp d
        else b x t * a.mulVec φ.amp d
      else 0 := by
  rw [postB, keep_mul_apply]
  by_cases h : c = c'
  · subst c'
    by_cases hc : c = 0
    · simp [preB_apply, hc, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · simp [preB_apply, hc, mul_ite]
  · simp [preB_apply, h]

theorem toLate_apply (c c' : Fin 2) (z x t : T) :
    toLate φ a b (z,c,x) (c',t) =
      if c = c' then
        if c = 0 then (b * a) x t * φ.amp z
        else b z t * a.mulVec φ.amp x
      else 0 := by
  rw [toLate, rewire_mul_apply]
  by_cases hc : c = 0 <;> simp [route, postB_apply, hc]

theorem late_apply (c c' : Fin 2) (z x t : T) :
    late φ a b a' (z,c,x) (c',t) =
      if c = c' then
        if c = 0 then (b * a) x t * a'.mulVec φ.amp z
        else (a' * b) z t * a.mulVec φ.amp x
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

/-- Eq. (ordinary) at the operator level, for all control and data indices. -/
theorem kraus_apply (c c' : Fin 2) (x d t : T) :
    kraus φ a b a' ((c,x),d) (c',t) =
      if c = c' then
        if c = 0 then (b * a) x t * a'.mulVec φ.amp d
        else (a' * b) x t * a.mulVec φ.amp d
      else 0 := by
  rw [kraus, rewire_mul_apply]
  by_cases hc : c = 0 <;> simp [restore, late_apply, hc]

private theorem then_query {P : Type u} {Q : Type v} {S : Type w}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    {I : Type x} {J : Type y} [Fintype I] [Fintype J]
    {Φ : Channel P Q} {Ψ : Channel Q S}
    {K : I → Matrix Q P ℂ} {L : J → Matrix S Q ℂ}
    (hΦ : Φ.map = MatrixMap.ofKraus K) (hΨ : Ψ.map = MatrixMap.ofKraus L) :
    (Ψ.comp Φ).map = MatrixMap.ofKraus (fun p : I × J => L p.2 * K p.1) := by
  change Ψ.map.comp Φ.map = _
  rw [hΦ, hΨ, MatrixMap.ofKraus_comp_ofKraus]

private theorem permute {P : Type u} {Q : Type v}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (e : P ≃ Q) (X : CMatrix P) :
    (Channel.reindex e).map X = (ReferenceIsometry.ofEquiv e).matrix * X *
      (ReferenceIsometry.ofEquiv e).matrixᴴ :=
  MatrixMap.ofReferenceIsometry_apply (ReferenceIsometry.ofEquiv e) X

theorem joint_map {I : Type v} {J : Type w} [Fintype I] [Fintype J]
    (A B : Channel T T) {K : I → CMatrix T} {L : J → CMatrix T}
    (hA : A.map = MatrixMap.ofKraus K) (hB : B.map = MatrixMap.ofKraus L) :
    (joint φ A B).map =
      MatrixMap.ofKraus (fun p : (I × J) × I => kraus φ (K p.1.1) (L p.1.2) (K p.2)) := by
  have hp : ∀ X, (ABA.prepare φ).map X =
      (ABA.prepareIso φ).matrix * X * (ABA.prepareIso φ).matrixᴴ :=
    MatrixMap.ofReferenceIsometry_apply (ABA.prepareIso φ)
  have ha := prod_id_ofKraus (Fin 2 × T) A hA
  have h₁ := post_isometry (pre_isometry hp ha) (permute (route T 1))
  have h₂ := then_query h₁ (prod_id_ofKraus (Fin 2 × T) B hB)
  have h₃ := then_query (post_isometry h₂ (permute (route T 0))) ha
  exact post_isometry h₃ (permute (restore T))

end

end QuantumSwitch.OrdinaryABA
