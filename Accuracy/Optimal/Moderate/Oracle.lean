import Accuracy.Lower.Frame.Channel

/-!
# Moderate query counts. The rare answer channel

The input stage and the logical copy are distinct. Only the stage is
recorded in the active private metric. On the inert branch the channel
outputs the copy in stage zero, which is orthogonal to both active
outputs. Inputs from stage two are reset, with an independent private
flag. This realizes the six-sector version of the channel.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k : ℕ} [NeZero k]

def coeff (p : ℝ) : ℂ := (Real.sqrt p : ℂ)

@[simp] theorem conj_coeff (p : ℝ) : conj (coeff p) = coeff p := by simp [coeff]

theorem coeff_sq {p : ℝ} (hp : 0 ≤ p) : coeff p * coeff p = (p : ℂ) := by
  rw [coeff, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt hp]

def active (L : CMatrix (Record k)) (p : ℝ) (u : Target k) (i : Fin k) :
    Record k → ℂ :=
  if u.1 = 0 then fun e => L e (0,u.2.2,i)
  else if u.1 = 1 then fun e => coeff p * L e (1,u.2.2,i)
  else 0

/-- Right private coordinates separate the inert outcome from the reset. -/
def extra (p : ℝ) (u : Target k) (e : Record k) (y : Target k) : ℂ :=
  if u.1 = 1 then
    coeff (1-p) * ket (0,1,u.2.2) e * ket (0,u.2.1,0) y
  else if u.1 = 2 then ket (u.2.1,0,u.2.2) e * ket (1,0,0) y
  else 0

def query (L : CMatrix (Record k)) (p : ℝ) (V : Basis k) : Oracle k :=
  Sum.elim (fun e => Matrix.of fun y u =>
    bell k * ∑ i, display V u i y * active L p u i e)
    (fun e => Matrix.of fun y u => extra p u e y)

@[simp] theorem query_left (L : CMatrix (Record k)) (p : ℝ) (V : Basis k)
    (e : Record k) (y u : Target k) :
    query L p V (.inl e) y u = bell k * ∑ i, display V u i y * active L p u i e := rfl

@[simp] theorem query_right (L : CMatrix (Record k)) (p : ℝ) (V : Basis k)
    (e : Record k) (y u : Target k) : query L p V (.inr e) y u = extra p u e y := rfl

omit [NeZero k] in
theorem active_pair (G : Geometry k) (p : ℝ) (s : Fin 3) (a b : Bit) (x y i j : Fin k) :
    overlap (active G.L p (s,a,x) i) (active G.L p (s,b,y) j) =
    if s = 0 then if (x,i) = (y,j) then 1 else 0
    else if s = 1 then coeff p * coeff p * (if (x,i) = (y,j) then 1 else 0)
    else 0 := by
  fin_cases s
  · exact G.rec_same 0 x y i j
  · change (∑ e, conj (coeff p * G.recVec 1 x i e) * (coeff p * G.recVec 1 y j e)) =
      coeff p * coeff p * (if (x,i) = (y,j) then 1 else 0)
    rw [← G.rec_same 1 x y i j, overlap, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [map_mul, conj_coeff]
    ring
  · simp [active, overlap]

theorem query_left_pair (G : Geometry k) {p : ℝ} (hp : 0 ≤ p) (V : Basis k)
    (u v : Target k) :
    (∑ e, ∑ y, conj (query G.L p V (.inl e) y u) * query G.L p V (.inl e) y v) =
      if u = v then if u.1 = 0 then 1 else if u.1 = 1 then (p : ℂ) else 0 else 0 := by
  simp only [query_left, tensor_pair, conj_bell, bell_sq]
  rcases u with ⟨s,a,x⟩
  rcases v with ⟨t,b,y⟩
  have hz (w : Record k → ℂ) : overlap w 0 = 0 := by simp [overlap]
  have hw (w : Record k → ℂ) : overlap 0 w = 0 := by simp [overlap]
  have hnil (c : Bit) (z i : Fin k) : active G.L p (2,c,z) i = 0 := rfl
  fin_cases s <;> fin_cases t <;>
    simp [display, hnil, active_pair, hz, hw, coeff_sq hp, ite_and]
  all_goals
    by_cases ha : a = b
    · subst b
      by_cases h : x = y <;> simp [h, NeZero.ne k]
    · simp [ha]

theorem extra_disjoint (hk : 2 ≤ k) (p : ℝ) (a b : Bit) (x y : Fin k) (u v : Target k) :
    (∑ e, conj (extra p (1,a,x) e u) * extra p (2,b,y) e v) = 0 := by
  have h : (1 : Fin k) ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    simp [Nat.mod_eq_of_lt (show 1 < k by omega)] at this
  simp [extra, ket, mul_ite, h]

theorem query_right_pair (L : CMatrix (Record k)) {p : ℝ} (hp : p ≤ 1)
    (V : Basis k) (u v : Target k) :
    (∑ e, ∑ y, conj (query L p V (.inr e) y u) * query L p V (.inr e) y v) =
      if u = v then if u.1 = 0 then 0 else if u.1 = 1 then ((1-p : ℝ) : ℂ) else 1 else 0 := by
  rcases u with ⟨s,a,x⟩
  rcases v with ⟨t,b,y⟩
  fin_cases s <;> fin_cases t <;>
    simp [extra, ket, mul_ite]
  all_goals
    by_cases ha : a = b <;> by_cases hx : x = y <;>
      simp [ha,hx,coeff_sq (sub_nonneg.mpr hp)]

theorem query_isometry (G : Geometry k) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (V : Basis k) : ∑ e, (query G.L p V e)ᴴ * query G.L p V e = 1 := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl, Fintype.sum_sum_type,
    query_left_pair G hp V, query_right_pair G.L hu V, Matrix.one_apply]
  split_ifs <;> simp

def channel (G : Geometry k) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (V : Basis k) : Channel (Target k) (Target k) where
  map := MatrixMap.ofKraus (query G.L p V)
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := by
    apply MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one
    simpa [MatrixMap.krausAdjoint] using query_isometry G hp hu V
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (MatrixMap.ofKraus_completelyPositive _)

end QuantumSwitch.Accuracy.Optimal.Moderate
