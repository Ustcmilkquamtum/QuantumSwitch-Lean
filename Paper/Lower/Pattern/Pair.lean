import Paper.Lower.Pattern.Polynomial

/-!
# Two stored inputs and two retained Bell halves in the record coordinates
-/

namespace QuantumSwitch.Paper.Lower.Pattern

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Haar (BiPoly BiHom bvalue mixed)
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {E : Type} {p t : Fin n}

/-- Overwrite the two named coordinates and no other records. -/
def pair (p t : Fin n) (x : Fin n → E) (a b : E) := update (update x t b) p a

@[simp] theorem pair_left (p t : Fin n) (x : Fin n → E) (a b : E) :
    pair p t x a b p = a := update_self _ _ _

theorem pair_right (h : p ≠ t) (x : Fin n → E) (a b : E) :
    pair p t x a b t = b := by simp [pair,h.symm]

theorem pair_other {u : Fin n} (hu : u ≠ p) (ht : u ≠ t) (x : Fin n → E) (a b : E) :
    pair p t x a b u = x u := by simp [pair,hu,ht]

theorem pair_swap (h : p ≠ t) (x : Fin n → E) (a b : E) :
    pair p t x a b = pair t p x b a := update_comm h.symm _ _ _

@[simp] theorem pair_self (p t : Fin n) (x : Fin n → E) : pair p t x (x p) (x t) = x := by
  simp [pair]

@[simp] theorem pair_last (p t : Fin n) (x : Fin n → E) (a b y z : E) :
    pair p t (pair p t x a b) y z = pair p t x y z := by
  funext u
  by_cases hu : u = p
  · subst u; simp
  by_cases ht : u = t
  · subst u; simp [pair,hu]
  simp [pair,hu,ht]

theorem pair_eq (x : Fin n → E) {a b : E} (ha : x p = a) (hb : x t = b) :
    pair p t x a b = x := by rw [← ha,← hb,pair_self]

variable {T X L : Register} (c : Comb T X (L.tensor T) n) (l : L)

def slotState (p t : Fin n) (v : History c) (h : Fin n → T × T) (k : c.env)
    (a b u : T) : ℂ :=
  v (a,pair p t h (a,u) (u,b),k,l,b)

def β (T : Type) [Fintype T] : ℂ := (Real.sqrt (Fintype.card T) : ℂ)⁻¹

theorem β_square (T : Type) [Fintype T] :
    β T ^ 2 = (Fintype.card T : ℂ)⁻¹ := by
  rw [β, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
    Complex.ofReal_natCast]

theorem β_weight (T : Type) [Fintype T] :
    ‖β T‖ ^ 2 = (Fintype.card T : ℝ)⁻¹ := by
  rw [← norm_pow,β_square,norm_inv,Complex.norm_natCast]

/-- The three Bell bras. Vacant positions are reset to d in the common
record space, making this map an isometric copy of the reduced output. -/
def bras (d : T × T) (p t : Fin n) (v : History c) (o : Records c) : ℂ :=
  if o.1 p = d ∧ o.1 t = d then
    β T ^ 3 * ∑ a, ∑ b, ∑ u, slotState c l p t v o.1 o.2 a b u else 0

theorem bras_at (d : T × T) (p t : Fin n) (v : History c)
    (h : Fin n → T × T) (k : c.env) :
    bras c l d p t v (pair p t h d d,k) =
      β T ^ 3 * ∑ a, ∑ b, ∑ u, slotState c l p t v h k a b u := by
  have he : pair p t h d d t = d := by
    by_cases hpt : p = t
    · subst p; simp
    exact pair_right hpt _ _ _
  simp [bras,he,slotState]

end

end QuantumSwitch.Paper.Lower.Pattern
