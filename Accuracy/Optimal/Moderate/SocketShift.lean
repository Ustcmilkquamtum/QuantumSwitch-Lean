import Accuracy.Optimal.Moderate.Pattern

/-! # Coordinate form of the Bell move -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k h g : ℕ} {G : Type} {X Y I J : Finset (Fin n)} {s t : Fin n}

def socketShift (b : Bool) (t : Fin n) (x : Site n → Fin k) (a : Fin k) :=
  update (update (x ∘ turn b t) (socket b) a) (half t) a

theorem socketShift_live (b : Bool) (t : Fin n) (x : Site n → Fin k) (a : Fin k) :
    socketShift b t x a (socket b) = a := by
  rw [socketShift,update_of_ne (socket_half b t),update_self]

theorem socketShift_other (b : Bool) (t : Fin n) (x : Site n → Fin k) (a : Fin k) :
    socketShift b t x a (socket (!b)) = x (stored t) := by
  have hn : (socket (!b) : Site n) ≠ socket b := by cases b <;> simp [socket,ref,target]
  rw [socketShift,update_of_ne (socket_half (!b) t),update_of_ne hn,Function.comp_apply,turn_return]

theorem stained_shift (b : Bool) (t : Fin n) (x : Site n → Fin k) (a : Fin k) (c : Pattern n)
    (e : Colour) : stained (update c t e) (socketShift b t x a) =
      update (stained c x) t (e,x (socket b),a) := by
  funext i
  have hn : stored i ≠ socket b := by cases b <;> simp [stored,socket,ref,target]
  have he : stored i ≠ half t := by simp [stored,half]
  by_cases h : i = t
  · subst i
    simp [stained,socketShift,he,hn,turn_store]
  have hh : half i ≠ half t := by simp [half,h]
  simp [stained,socketShift,h,he,hn,turn_other _ h,hh,(socket_half b i).symm,turn_half]

theorem cloud_shift_forward (c : Pattern n) (t : Fin n) (e : Colour) (v : Dense k n G)
    (x : Site n → Fin k) (a : Fin k) (g : G) :
    cloud (update c t e) v (socketShift false t x a,g) =
      v ((x (stored t),a),update (stained c x) t (e,x target,a),g) := by
  rw [cloud_apply,stained_shift]
  exact congrArg (fun y => v (y,update (stained c x) t (e,x target,a),g))
    (Prod.ext (socketShift_other false t x a) (socketShift_live false t x a))

theorem cloud_shift_reverse (c : Pattern n) (t : Fin n) (e : Colour) (v : Dense k n G)
    (x : Site n → Fin k) (a : Fin k) (g : G) :
    cloud (update c t e) v (socketShift true t x a,g) =
      v ((a,x (stored t)),update (stained c x) t (e,x ref,a),g) := by
  rw [cloud_apply,stained_shift]
  exact congrArg (fun y => v (y,update (stained c x) t (e,x ref,a),g))
    (Prod.ext (socketShift_live true t x a) (socketShift_other true t x a))

theorem bellMove_scaled [NeZero k] (b : Bool) (t : Fin n) (u : Wave n (Fin k) G)
    (x : Site n → Fin k) (g : G) :
    (8 * k : ℂ) * bellMove b t u (x,g) =
    if x (socket (!b)) = x (half t) then ∑ a, 8 * u (socketShift b t x a,g) else 0 := by
  rw [bellMove,Module.End.mul_apply,rewire_apply,link_apply (socket_half b t)]
  simp only [Function.comp_apply,turn_socket,turn_half,Fintype.card_fin,socketShift]
  split
  · rw [← mul_assoc,mul_assoc (8:ℂ) k, mul_inv_cancel₀ (by exact_mod_cast NeZero.ne k),
      mul_one,Finset.mul_sum]
  · exact mul_zero _


end QuantumSwitch.Accuracy.Optimal.Moderate
