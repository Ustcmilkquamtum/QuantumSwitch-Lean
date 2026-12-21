import Accuracy.Optimal.Moderate.PortPerm

/-!
# A one-site mark as a Bell projection and a permutation

The two orientations interchange the external wires. The half-record
wire is fixed by the permutation.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {m n h g k : ℕ} {S T G : Type} [DecidableEq S] [Fintype T] [DecidableEq T]
  {I J : Finset (Fin n)} {s t : Fin n}

omit [Fintype T] [DecidableEq T] in
theorem perm_update (p : Perm S) (x : S → T) (i : S) (a : T) :
    update (x ∘ p) i a = update x (p i) a ∘ p := by
  funext j
  by_cases h : j = i
  · subst j; simp
  simp [h,p.injective.ne h]

theorem rewire_link (p : Perm S) {i j : S} (hij : i ≠ j) (u : Vec S T G) :
    rewire p (link i j u) = link (p i) (p j) (rewire p u) := by
  funext ⟨x,g⟩
  rw [rewire_apply,link_apply hij,link_apply (p.injective.ne hij)]
  simp only [Function.comp_apply,rewire_apply,perm_update]

def socket (b : Bool) : Site n := if b then ref else target

theorem socket_half (b : Bool) (t : Fin n) : socket b ≠ half t := by
  cases b <;> simp [socket,ref,target,half]

def turn (b : Bool) (t : Fin n) : Perm (Site n) :=
  swap (socket (!b)) (stored t) * swap (stored t) (socket b)

theorem turn_inv (b : Bool) (t : Fin n) : (turn b t)⁻¹ = turn (!b) t := by
  simp [turn,swap_comm]

theorem turn_socket (b : Bool) (t : Fin n) : turn b t (socket b) = socket (!b) := by
  simp [turn]

theorem turn_return (b : Bool) (t : Fin n) : turn b t (socket (!b)) = stored t := by
  have hn : socket (!b) ≠ stored t := by cases b <;> simp [socket,ref,target,stored]
  have he : (socket (!b) : Site n) ≠ socket b := by cases b <;> simp [socket,ref,target]
  simp [turn,swap_apply_of_ne_of_ne hn he]

theorem turn_store (b : Bool) (t : Fin n) : turn b t (stored t) = socket b := by
  have hn : socket b ≠ stored t := by cases b <;> simp [socket,ref,target,stored]
  have he : (socket b : Site n) ≠ socket (!b) := by cases b <;> simp [socket,ref,target]
  simp [turn,swap_apply_of_ne_of_ne he hn]

theorem turn_other (b : Bool) (h : s ≠ t) : turn b t (stored s) = stored s := by
  have hn (d : Bool) : stored s ≠ socket d := by cases d <;> simp [socket,ref,target,stored]
  have he : stored s ≠ stored t := by simp [stored,h]
  simp [turn,swap_apply_of_ne_of_ne he (hn b),swap_apply_of_ne_of_ne (hn (!b)) he]

theorem turn_half (b : Bool) (t s : Fin n) : turn b t (half s) = half s := by
  have he : half s ≠ stored t := by simp [stored,half]
  simp [turn,swap_apply_of_ne_of_ne he (socket_half b s).symm,
    swap_apply_of_ne_of_ne (socket_half (!b) s).symm he]

def bellMove (b : Bool) (t : Fin n) : Module.End ℂ (Wave n T G) :=
  rewire (turn b t) * link (socket b) (half t)

theorem bellMove_alt (b : Bool) (t : Fin n) (v : Wave n T G) :
    bellMove b t v = link (socket (!b)) (half t) (rewire (turn b t) v) := by
  rw [bellMove,Module.End.mul_apply,rewire_link _ (socket_half b t),turn_socket,turn_half]

theorem bellMove_shrink (b : Bool) (hIJ : I ⊆ J) (ht : t ∉ I)
    {v : Wave n T G} (hv : row (ys J) h v = v) : row (ys I) h (bellMove b t v) = bellMove b t v := by
  have hs (i) : ys I i ≠ socket b := (socket_half b _).symm
  have he (i) : ys I i ≠ half t := by
    intro e
    have h : inside I i = t := by simpa [ys,half] using e
    exact ht (h ▸ inside_mem I i)
  have hp (i) : turn b t (ys I i) = ys I i := turn_half _ _ _
  rw [bellMove,Module.End.mul_apply,row,ports_rewire _ _ hp,ports_link _ hs he]
  rw [show (ports (ys I)).act (rowCut T I.card h) v = v from shrink_row hIJ hv]

variable [Fintype G]

theorem bellMove_adjoint (b : Bool) (t : Fin n) (u v : Wave n T G) :
    overlap u (bellMove b t v) = overlap (bellMove (!b) t u) v := by
  rw [bellMove,Module.End.mul_apply,← rewire_overlap (turn b t)⁻¹,rewire_restore,
    link_adjoint (socket_half b t),bellMove_alt,turn_inv,Bool.not_not]

theorem bellMove_pair (b : Bool) (t : Fin n) (u v : Wave n T G) :
    overlap u (bellMove b t v) =
      overlap (link (socket (!b)) (half t) u)
        (rewire (turn b t) (link (socket b) (half t) v)) := by
  change _ = overlap _ (bellMove b t v)
  rw [bellMove_alt,← link_adjoint (socket_half (!b) t),link_square (socket_half (!b) t)]


end QuantumSwitch.Accuracy.Optimal.Moderate
