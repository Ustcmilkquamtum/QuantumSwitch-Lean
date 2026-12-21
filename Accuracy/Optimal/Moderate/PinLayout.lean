import Accuracy.Optimal.Moderate.Pins

/-! # Exact private coordinates of two exposed positions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {A : Type} {t s : Fin n} {C : Protocol k n}
  {M : Machine k n} {D : Fin n → Geometry k}


variable [NeZero k]

def point (t s : Fin n) (x y : Pair k) : Pairs n k :=
  update (update 0 s y) t x

def vacantPair (t s : Fin n) (z : Pairs n k) : Pairs n k :=
  update (update z t 0) s 0

theorem point_left (t s : Fin n) (x y : Pair k) : point t s x y t = x := update_self _ _ _

theorem point_right (h : t ≠ s) (x y : Pair k) : point t s x y s = y := by
  simp [point,h.symm]

theorem point_clear (h : t ≠ s) (x y : Pair k) : vacantPair t s (point t s x y) = 0 := by
  funext i
  by_cases hi : i = t <;> by_cases hj : i = s <;>
    simp [vacantPair,point,hi,hj,h]

theorem point_unique {z : Pairs n k} {x y : Pair k} (hv : vacantPair t s z = 0)
    (hx : z t = x) (hy : z s = y) : z = point t s x y := by
  funext i
  by_cases hi : i = t
  · subst i
    exact hx.trans (point_left _ _ _ _).symm
  · by_cases hj : i = s
    · subst i
      simp [point,hi,hy]
    · have he := congrFun hv i
      simpa [vacantPair,point,hi,hj] using he

def startRead (M : Machine k n) (D : Fin n → Geometry k)
    (t s : Fin n) (v : State C) : Batch C (M.Memory M.start) :=
  prepare D 0 t s ((Ensemble.seed M C).vector () v)

theorem start_entry (M : Machine k n) (D : Fin n → Geometry k)
    (t s : Fin n) (h : t ≠ s) (v : State C) (z : Pairs n k) (a : M.Memory M.start) :
    entry (startRead M D t s v) z a =
      if vacantPair t s z = 0 ∧ a = M.initial then
        (4 : ℂ)⁻¹ • twoRead D t s (z t) (z s) v else 0 := by
  have he (w : Pairs n k) :
      entry ((Ensemble.seed M C).vector () v) w a =
        if w = 0 ∧ a = M.initial then v else 0 := by
    funext i
    simp [entry,ite_apply]
  have hf : (2 : ℂ)⁻¹ * 2⁻¹ = 4⁻¹ := by norm_num
  have ha {U : Batch C (M.Memory M.start)} (z : Pairs n k) :
      entry ((2 : ℂ)⁻¹ • U) z a = (2 : ℂ)⁻¹ • entry U z a := rfl
  rw [startRead,prepare_start,readSlot_active,readSlot_active,ha,release_entry,ha,
    release_entry,he]
  simp only [vacantPair,twoRead,update_of_ne h.symm]
  split <;> rename_i hz <;> simp [smul_smul,hf,hz]


end QuantumSwitch.Accuracy.Optimal.Moderate
