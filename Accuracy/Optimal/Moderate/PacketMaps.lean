import Accuracy.Optimal.Moderate.AveragePacket

/-! # Linear functionals of the raw array -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable {P Q : RecordOp k n} {m u : Pair k} {c : Packet D}

def sampleMap (D : Protocol k n) (Y : Finset (Fin n)) (α : ℝ) (x : Draw k)
    (m u : Pair k) : Packet D →ₗ[ℂ] (Tape k n → ℂ) where
  toFun c := samples D c Y α x m u
  map_add' c e := by simp only [samples_eq,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [samples_eq,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

def hitMap (D : Protocol k n) (Y : Finset (Fin n)) (α : ℝ) (x : Draw k)
    (m u : Pair k) (P : RecordOp k n) : Packet D →ₗ[ℂ] ℂ :=
  (valueAt P (emptyTape k n)).comp (sampleMap D Y α x m u)

theorem hitMap_apply (D : Protocol k n) (Y : Finset (Fin n)) (α : ℝ) (x : Draw k)
    (m u : Pair k) (P : RecordOp k n) (c : Packet D) :
    hitMap D Y α x m u P c = hit D c Y α m u P x := rfl

def testMap (D : Protocol k n) (Y : Finset (Fin n)) (α : ℝ) (x : Draw k) :
    Packet D →ₗ[ℂ] ℂ :=
  ∑ m, ∑ u, tester x m u • hitMap D Y α x m u 1

theorem testMap_apply (D : Protocol k n) (Y : Finset (Fin n)) (α : ℝ) (x : Draw k)
    (c : Packet D) :
    testMap D Y α x c = visible x (samples D c Y α x) := by
  simp only [testMap,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

def termMap (D : Protocol k n) (X Y : Finset (Fin n)) (w : List Bool) (α : ℝ) (x : Draw k)
    (m l u r : Pair k) : Packet D →ₗ[ℂ] ℂ :=
  hitMap D Y α x m u (plusB.block X Y u r * markPath k X Y w l m)

theorem term_hit (D : Protocol k n) (c : Packet D) (X Y : Finset (Fin n)) (w : List Bool)
    (α : ℝ) (x : Draw k) (m l u r : Pair k) :
    term X Y w (samples D c Y α x) m l u r =
      hit D c Y α m u (plusB.block X Y u r * markPath k X Y w l m) x := rfl

def closeMap (D : Protocol k n) (X Y : Finset (Fin n)) (w : List Bool) (α : ℝ) (x : Draw k) :
    Packet D →ₗ[ℂ] ℂ :=
  closeScale k w • ∑ m, ∑ l, ∑ u, termMap D X Y w α x m l u l

def openMap (D : Protocol k n) (X Y : Finset (Fin n)) (w : List Bool) (α : ℝ) (x : Draw k) :
    Packet D →ₗ[ℂ] ℂ :=
  openScale k w • ∑ m, ∑ l, ∑ u, ∑ r,
    (coord x 0 l * conj (coord x 0 r)) • termMap D X Y w α x m l u r

theorem closeMap_apply (D : Protocol k n) (X Y : Finset (Fin n)) (w : List Bool)
    (α : ℝ) (x : Draw k) (c : Packet D) :
    closeMap D X Y w α x c = closeForm X Y w (samples D c Y α x) := by
  simp only [closeMap,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem openMap_apply (D : Protocol k n) (X Y : Finset (Fin n)) (w : List Bool)
    (α : ℝ) (x : Draw k) (c : Packet D) :
    openMap D X Y w α x c = openForm X Y w (coord x 0) (samples D c Y α x) := by
  simp only [openMap,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl


end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
