import Accuracy.Optimal.Moderate.VaryingSlot

/-! # The entire polynomial, with an arbitrary fixed list of previous insertions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

open Function
variable {J : Type} [Fintype J] {neg : Bool} {i : Axis k} {S : J → Finset (Fin n)}
  {E : J → Stamp k} {a : J → ℂ} {t : Fin n}

abbrev Packet (D : Protocol k n) := Array2 k (RawIndex D)

def samples (D : Protocol k n) (c : Packet D) (Y : Finset (Fin n))
    (α : ℝ) (x : Draw k) : Readings k n :=
  readTape D c (pairMetrics Y (overA α x) (overB α x))

theorem samples_eq (D : Protocol k n) (c : Packet D) (Y : Finset (Fin n))
    (α : ℝ) (x : Draw k) (m u : Pair k) :
    samples D c Y α x m u = ∑ e, c e m u • monomial Y α e.1.1 e.2 x := by
  funext z
  rw [Finset.sum_apply]
  rfl

theorem samples_smooth (D : Protocol k n) (c : Packet D) (Y : Finset (Fin n))
    (α : ℝ) (m u : Pair k) (z : Tape k n) :
    ContDiff ℝ 1 (fun x => samples D c Y α x m u z) := by
  simp only [samples_eq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply ContDiff.sum (f := fun e x => c e m u * monomial Y α e.1.1 e.2 x z)
  exact fun e _ => contDiff_const.mul (monomial_smooth _ _ _ _ _)

def replace (S : J → Finset (Fin n)) (E : J → Stamp k) (a : J → ℂ) : RecordOp k n :=
  ∑ j, a j • ∑ t ∈ S j, stamp t (E j)

theorem replace_apply (S : J → Finset (Fin n)) (E : J → Stamp k) (a : J → ℂ)
    (F : Tape k n → ℂ) (z : Tape k n) :
    replace S E a F z = ∑ j, a j * ∑ t ∈ S j, stamp t (E j) F z := by
  simp only [replace,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]

theorem Varies.on_samples (h : Varies neg i Y α x S E a) (D : Protocol k n)
    (c : Packet D) (m u : Pair k) (z : Tape k n) :
    direction neg i (fun y => samples D c Y α y m u z) x =
      replace S E a (samples D c Y α x m u) z := by
  simp only [samples_eq,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [direction_sum _ _ _ (A := fun e y => c e m u * monomial Y α e.1.1 e.2 y z)
    (fun e _ => ((monomial_smooth _ _ _ _ _).differentiable one_ne_zero _).const_mul _)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [direction_const_mul _ _ _ ((monomial_smooth _ _ _ _ _).differentiable one_ne_zero _),
    h.on_monomial,replace_apply]

def Commutes (P : RecordOp k n) : Prop := ∀ t e, Commute P (stamp t e)

theorem Commutes.replace {P : RecordOp k n} (h : Commutes P)
    (S : J → Finset (Fin n)) (E : J → Stamp k) (a : J → ℂ) :
    Commute P (Prior.replace S E a) := by
  show _ * _ = _ * _
  rw [Prior.replace,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul]
  exact congrArg (a j • ·) (Finset.sum_congr rfl fun t _ => (h t _).eq)

def valueAt (P : RecordOp k n) (z : Tape k n) : (Tape k n → ℂ) →ₗ[ℂ] ℂ where
  toFun f := P f z
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

theorem marked_smooth (D : Protocol k n) (c : Packet D) (Y : Finset (Fin n))
    (α : ℝ) (m u : Pair k) (P : RecordOp k n) (z : Tape k n) :
    ContDiff ℝ 1 (fun x => P (samples D c Y α x m u) z) := by
  let L := (valueAt P z).toContinuousLinearMap.restrictScalars ℝ
  have hf : ContDiff ℝ 1 (fun x => samples D c Y α x m u) :=
    contDiff_pi.mpr (samples_smooth _ _ _ _ _ _)
  exact L.contDiff.comp hf

theorem Varies.marked (h : Varies neg i Y α x S E a) (D : Protocol k n)
    (c : Packet D) (m u : Pair k) {P : RecordOp k n} (hP : Commutes P) (z : Tape k n) :
    direction neg i (fun y => P (samples D c Y α y m u) z) x =
      replace S E a (P (samples D c Y α x m u)) z := by
  have he := direction_linear neg i (valueAt P z) (F := fun y => samples D c Y α y m u)
    (x := x) (fun z' => (samples_smooth _ _ _ _ _ _ z').differentiable one_ne_zero _)
  simp only [h.on_samples] at he
  exact he.trans (congrFun (congrArg (fun Q : RecordOp k n => Q (samples D c Y α x m u))
    (hP.replace S E a).eq) z)


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
