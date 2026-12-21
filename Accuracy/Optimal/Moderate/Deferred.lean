import Accuracy.Optimal.Moderate.Visible

/-! # Moving the metric factors past the complete physical history -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} [NeZero k] {C : Protocol k n}

omit [NeZero k] in
theorem lift_active (G : Geometry k) (p : ℝ) (u : Target k) (j : Fin k) :
    G.L *ᵥ active 1 p u j = active G.L p u j := by
  funext e
  rcases u with ⟨a,c,i⟩
  fin_cases a <;> simp [active, Matrix.mulVec,dotProduct, Matrix.one_apply,
    mul_comm]

theorem lift_query (G : Geometry k) (p : ℝ) (V : Basis k) :
    changeRecord (T := Wire k) G.liftMatrix (query 1 p V) = query G.L p V := by
  funext e
  ext y u
  cases e with
  | inl e =>
    simp only [changeRecord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type,Geometry.liftMatrix,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,query_left,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← lift_active G p u j,Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  | inr e =>
    simp [changeRecord,Fintype.sum_sum_type,Geometry.liftMatrix, Matrix.one_apply,
      ite_smul]

theorem raw_fills (p : ℝ) (A B : Location k n) :
    (fun t => changeRecord (T := Wire k) (B.filters A t) (fills p A.raw B.raw t)) =
      fills p A B := by
  funext t
  by_cases ht : t ∈ B.slots
  · have h : t ∈ B.raw.slots := ht
    simp only [Location.filters,Location.labels,fills,ite_eq_left ht,ite_eq_left h]
    exact lift_query B.G p B.V
  · have h : t ∉ B.raw.slots := ht
    simp only [Location.filters,Location.labels,fills,ite_eq_right ht,ite_eq_right h]
    exact lift_query A.G p A.V

theorem full_lift (C : Protocol k n) (p : ℝ) (A B : Location k n) (b c : Bit) :
    full C p A B b c = act C (B.filters A) (full C p A.raw B.raw b c) := by
  rw [full,full,act_trajectory,raw_fills]

theorem stripped_lift (C : Protocol k n) (p : ℝ) (A B : Location k n) (b c : Bit) :
    stripped C p A B b c = act C (B.filters A) (stripped C p A.raw B.raw b c) := by
  rw [stripped,stripped,compress,compress,← act_out,← full_lift]
  fin_cases b <;> rfl

def data (C : Protocol k n) (p : ℝ) (A B : Location k n) : Array2 k (RawIndex C) :=
  fun a i j => coefficient (C := C)
    (readPair (physicalKraus C (fills p A.raw B.raw)) 0 B.V 0)
    (fun e r => readPair (physicalKraus C (fills p A.raw B.raw)) 1 A.V 0 e r.swap) i j a

theorem raw_observe (C : Protocol k n) (p : ℝ) (A B : Location k n) (i j : Pair k)
    (M : PrivateFactors k n) :
    observe (unitEntry i) (unitEntry j) (stripped C p A.raw B.raw 0 0)
      (act C M (exchange C (stripped C p A.raw B.raw 1 0))) =
      ∑ a, data C p A B a i j * kernel M a.1.1 a.2 := by
  rw [stripped_packed,stripped_packed,packed_exchange,observe_kernel]
  rfl

omit [NeZero k] in
theorem exchange_act (M : PrivateFactors k n) (v : State C) :
    exchange C (act C M v) = act C M (exchange C v) := by
  funext ⟨r,h,a,b,t,c,i⟩
  rw [exchange_apply,act_apply,act_apply]
  exact Finset.sum_congr rfl fun g _ =>
    congrArg (kernel M h g * ·) (exchange_apply (C := C) v r g a b t c i).symm

theorem cross_physical (C : Protocol k n) (p : ℝ) {A B : Location k n}
    (hd : Disjoint A.slots B.slots) (hc : A.slots ∪ B.slots = Finset.univ) (i j : Pair k) :
    cross (physicalKraus C (fills p A B)) A.V B.V i j =
      (Location.diagram C A B).read A.G.Z B.G.Z i j (data C p A B) := by
  have he : cross (physicalKraus C (fills p A B)) A.V B.V i j =
      observe (unitEntry i) (unitEntry j) (stripped C p A B 0 0)
        (exchange C (stripped C p A B 1 0)) := by
    rw [stripped_packed,stripped_packed,packed_exchange,observe_packed]
    rfl
  rw [he,stripped_lift C p A B 0 0,stripped_lift C p A B 1 0,exchange_act,
    observe_filters,raw_observe]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (data C p A B a i j * ·) (Location.untouched_kernel hd hc _ _)

end QuantumSwitch.Accuracy.Optimal.Moderate
