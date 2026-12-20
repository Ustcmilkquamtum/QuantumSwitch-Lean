import Accuracy.Lower.Rare.PerPattern
import Accuracy.Lower.Past.Wave

/-!
# Entry formula for a three-Bell test on the private replacement pattern
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Function Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Pair bell)
open QuantumSwitch.Paper.Lower.Reverse (Site P Q R ref stored half target link_apply QR)
open QuantumSwitch.Paper.Lower.Pattern (pair pair_other pair_right route)
open QuantumSwitch.Accuracy.Lower.Rare.Past (wave layout)

variable {k n : ℕ} (C : Protocol k n) {s t : Fin n}

def tested (s t : Fin n) (v : Vector C) (z : RecordSpace C) : ℂ :=
  let w := (layout C).symm z
  if w.1 s = replace ∧ w.1 t = replace then
    R t (Paper.Lower.Reverse.Q s t (P s (wave C w.1 v))) w.2
  else 0

theorem routed (hst : s ≠ t) (v : Vector C)
    (z : RecordSpace C) (hs : (z.1.1 s).1 = replace) (ht : (z.1.1 t).1 = replace)
    (u w x : Fin k) :
    wave C (pattern z.1.1) v
      (route (T := .dim k) s t ((layout C).symm z).2.1 u w x,z.1.2) =
      v ((pair s t z.1.1 (replace,u,x) (replace,x,w),z.1.2),u,w) := by
  let h := z.1.1
  let y := ((layout C).symm z).2.1
  let a := route (T := .dim k) s t y u w x
  have he : (fun i => ((pattern h) i,a (stored i),a (half i))) =
      pair s t h (replace,u,x) (replace,x,w) := by
    funext i
    by_cases hi : i = s
    · subst i
      simp [a,route,stored,ref,half,target,h,pattern,hs,hst]
    by_cases hj : i = t
    · subst i
      simp [a,route,stored,ref,half,target,h,pattern,ht,hst.symm,pair_right hst]
    simp [a,route,stored,ref,half,target,hi,hj,pair_other hi hj]
    rfl
  have hre : a ref = u := by simp [a,route,stored,ref]
  have hout : a target = w := by simp [a,route,stored,ref,target]
  change wave C (pattern h) v (a,z.1.2) = _
  rw [Past.wave_apply,he,hre,hout]

variable [NeZero k]

theorem tested_entry (hst : s ≠ t) (v : Vector C) (h : Fin n → Emission k)
    (l : C.env) (a d : Fin k) (hs : (h s).1 = replace) (ht : (h t).1 = replace) :
    tested C s t v ((h,l),a,d) =
      if (h s).2.2 = (h t).2.1 ∧ (h t).2.2 = d ∧ a = (h s).2.1 then
        bell k ^ 3 * hole C 0 s t v (pair s t h (choices k) (choices k),l)
      else 0 := by
  let z : RecordSpace C := ((h,l),a,d)
  let y := ((layout C).symm z).2.1
  have he := routed C hst v z hs ht
  unfold route at he
  change (if (h s).1 = replace ∧ (h t).1 = replace then
    R t (Paper.Lower.Reverse.Q s t (P s (wave C (pattern h) v))) (y,l) else 0) = _
  rw [ite_eq_left ⟨hs,ht⟩,← QR hst]
  have hv := hole_at C 0 hst v (h,l)
  dsimp only [inputPair,outputPair,ite_true] at hv
  rw [hv]
  unfold Paper.Lower.Reverse.Q R P
  simp only [link_apply (show half s ≠ stored t by simp [half,stored]),
    link_apply (show half t ≠ target by simp [half,target]),
    link_apply (show ref ≠ stored s by simp [ref,stored])]
  have hy₁ : y (half s) = (h s).2.2 := rfl
  have hy₂ : y (stored t) = (h t).2.1 := rfl
  have hy₃ : y (half t) = (h t).2.2 := rfl
  have hy₄ : y target = d := rfl
  have hy₅ : y ref = a := rfl
  have hy₆ : y (stored s) = (h s).2.1 := rfl
  simp only [update_of_ne (show half t ≠ stored t by simp [half,stored]),
    update_of_ne (show half t ≠ half s by simp [half,hst.symm]),
    update_of_ne (show target ≠ stored t by simp [target,stored]),
    update_of_ne (show target ≠ half s by simp [target,half]),
    update_of_ne (show ref ≠ target (n := n) by simp [ref,target]),
    update_of_ne (show ref ≠ half t by simp [ref,half]),
    update_of_ne (show ref ≠ stored t by simp [ref,stored]),
    update_of_ne (show ref ≠ half s by simp [ref,half]),
    update_of_ne (show stored s ≠ target by simp [target,stored]),
    update_of_ne (show stored s ≠ half t by simp [half,stored]),
    update_of_ne (show stored s ≠ stored t by simp [stored,hst]),
    update_of_ne (show stored s ≠ half s by simp [half,stored]),
    hy₁,hy₂,hy₃,hy₄,hy₅,hy₆,ite_and]
  by_cases hx : (h s).2.2 = (h t).2.1
  · by_cases hd : (h t).2.2 = d
    · by_cases ha : a = (h s).2.1
      · simp only [hx,hd,ha,ite_true,← Finset.mul_sum]
        have hh : (Fintype.card (Fin k):ℂ)⁻¹ = bell k ^ 2 := by
          simp [bell,inv_pow,← Complex.ofReal_pow]
        rw [hh]
        let f := fun u w x => v ((pair s t h (replace,u,x) (replace,x,w),l),u,w)
        have hm (u w x : Fin k) :
            wave C (pattern h) v
              (update (update (update (update (update (update y
                (half s) x) (stored t) x) (half t) w) target w) ref u) (stored s) u,l) =
            f u w x := he u w x
        simp only [hm]
        have hr : (∑ x, ∑ w, ∑ u, f u w x) = ∑ u, ∑ w, ∑ x, f u w x := by
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hr]
        unfold f
        ring
      · simp [hx,hd,ha]
    · simp [hx,hd]
  · simp [hx]

end QuantumSwitch.Accuracy.Lower.Rare
