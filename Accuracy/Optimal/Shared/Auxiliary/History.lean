import Accuracy.Optimal.Shared.Auxiliary.ActiveGate

/-!
# Histories of the two retirement procedures

Both versions use the same finite rule at every helper count. A history
keeps the helper count, released count, active projection and list of
unit directions. The number of slots may also include failed submissions.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young

structure Retirer (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (R : ℕ) where
  rule : ∀ n, SphereRule T (n+1) (3*R)
  resetTo : T

theorem retirer_exists (T : Type) [Fintype T] [DecidableEq T] [Nonempty T] (R : ℕ) :
    Nonempty (Retirer T R) := by
  classical
  exact ⟨⟨fun n => Classical.choice (sphereRule_exists T (n+1) (3*R)),Classical.arbitrary T⟩⟩

namespace Retirer

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {q n m R : ℕ} {Q : CMatrix T} {D : List (T → ℂ)} {d : Bool}
  (P : Retirer T R) (ph pa : ℝ)

abbrev Label (n : ℕ) := (P.rule n).Route

abbrev move (Q : CMatrix T) (r : P.Label n) := (P.rule n).route Q P.resetTo ph pa r

def record (Q : CMatrix T) (D : List (T → ℂ)) : P.Label n → List (T → ℂ)
  | .helper (some (_,j)) => unitize (Q *ᵥ (P.rule n).sample j) :: D
  | _ => D

inductive History (P : Retirer T R) (ph pa : ℝ) (d : Bool) : ℕ → ℕ → ℕ → CMatrix T → List (T → ℂ) → Prop
  | initial : History P ph pa d 0 0 0 1 []
  | skip {q n m : ℕ} {Q : CMatrix T} {D : List (T → ℂ)} : History P ph pa d q n m Q D → History P ph pa d (q+1) n m Q D
  | step {q n m : ℕ} {Q : CMatrix T} {D : List (T → ℂ)} (old : History P ph pa d q n m Q D) (r : P.Label n)
      (h : P.move ph pa Q r ≠ 0) :
      History P ph pa d (q+1) ((P.rule n).routeLen r) (m+r.isTest.toNat)
        (post (P.rule n) d Q r) (P.record Q D r)

structure Valid (R : ℕ) (d : Bool) (q n m : ℕ) (Q : CMatrix T) (D : List (T → ℂ)) : Prop where
  proj : IsStarProjection Q
  spent : n + m + D.length * R ≤ q
  lost : (1-Q).rank ≤ D.length
  fixed : d = false → Q = 1
  unit : ∀ v ∈ D, lengthSq v = 1
  removed : d = true → ∀ v ∈ D, Q *ᵥ v = 0
  pairwise : d = true → D.Pairwise (fun v w => star v ⬝ᵥ w = 0)

omit [Nonempty T] in
theorem Valid.idle (h : Valid R d q n m Q D) {n' m' : ℕ} (he : n'+m' ≤ n+m+1) :
    Valid R d (q+1) n' m' Q D :=
  { h with spent := by have := h.spent; omega }

omit [Nonempty T] in
theorem Valid.retire (h : Valid R d q n m Q D) {v : T → ℂ} (hv : Q *ᵥ v ≠ 0)
    {n' : ℕ} (he : n'+R = n+1) :
    Valid R d (q+1) n' m (if d then shrink Q v else Q) (unitize (Q *ᵥ v) :: D) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · split
    · exact shrink_proj h.proj _
    · exact h.proj
  · rw [List.length_cons,Nat.add_mul,one_mul]
    have := h.spent
    omega
  · rw [List.length_cons]
    split
    · exact (shrink_rank Q v).trans (Nat.add_le_add_right h.lost 1)
    · exact h.lost.trans (Nat.le_succ _)
  · intro hd
    simpa only [hd,Bool.false_eq_true,ite_false] using h.fixed hd
  · intro w hw
    rcases List.mem_cons.mp hw with he|hm
    · exact he.symm ▸ unitize_length hv
    · exact h.unit w hm
  · intro hd w hw
    rw [hd,ite_eq_left rfl]
    rcases List.mem_cons.mp hw with rfl|hm
    · exact unitize_removed h.proj _
    · rw [← shrink_mul h.proj,← Matrix.mulVec_mulVec,h.removed hd w hm,mulVec_zero]
  · intro hd
    refine List.pairwise_cons.mpr ⟨fun w hw => ?_,h.pairwise hd⟩
    rw [← unitize_active h.proj v,star_mulVec,← dotProduct_mulVec,
      show Qᴴ = Q from h.proj.isSelfAdjoint,h.removed hd w hw,dotProduct_zero]

theorem valid (hr : 0 < R) (e : P.History ph pa d q n m Q D) : Valid R d q n m Q D := by
  induction e with
  | initial => exact ⟨IsStarProjection.one _,by simp,by simp,by simp,by simp,by simp,by simp⟩
  | skip _ ih => exact ih.idle (by omega)
  | @step q n m Q D old r he ih =>
    cases r with
    | helper o =>
      rcases o with _ | ⟨s,j⟩
      · simpa only [SphereRule.routeLen,SphereRule.nextLen,Routing.isTest,Bool.toNat_false,
          add_zero,post,SphereRule.routeQ,SphereRule.nextQ,ite_self,record] using
          ih.idle (n':=n+1) (m':=m) (by omega)
      have hp : (P.rule n).process Q (some (s,j)) ≠ 0 := by
        intro hp
        apply he
        simp only [move,SphereRule.route,hp,Matrix.mul_zero,smul_zero]
      have hv := retire_nonzero (P.rule n) ih.proj hr hp
      exact ih.retire hv ((P.rule n).nextLen_count (some (s,j)))
    | _ =>
      simp only [post,SphereRule.routeQ,ite_self,record]
      exact ih.idle (by simp [SphereRule.routeLen,Routing.isTest,Nat.add_assoc])

end Retirer

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
