import QuantumSwitch.Haar.Laplacian
import QuantumSwitch.Haar.Coefficients
import QuantumSwitch.Young.Bell.Basic
import Mathlib.Analysis.Matrix.Order

/-! # A positive coefficient operator representing column replacement -/

open QIT Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype K] [DecidableEq K] {m : ℕ}

abbrev Labels (K : Type) (m : ℕ) := K × Words m K

/-- The entries of unnormalized Bell insertion have no dimension factor. -/
def link (K : Type) [DecidableEq K] (r : Fin m) :
    Matrix (Labels K m) (Young.Bell.Rest K r) ℂ :=
  fun p d => if p.1 = p.2 r ∧ Young.Bell.restrict K r p.2 = d then 1 else 0

def replacement (K : Type) [Fintype K] [DecidableEq K] (m : ℕ) : CMatrix (Labels K m) :=
  ∑ r : Fin m, link K r * (link K r)ᴴ

theorem replacement_pos :
    (replacement K m).PosSemidef :=
  Matrix.posSemidef_sum _ fun r _ => Matrix.posSemidef_self_mul_conjTranspose (link K r)

omit [Fintype K] [DecidableEq K] in
theorem label_update (r : Fin m) (u : K) (b c : Words m K) :
    (u = b r ∧ Young.Bell.restrict K r b = Young.Bell.restrict K r c) ↔
    b = Function.update c r u := by
  constructor
  · rintro ⟨rfl,he⟩
    funext s
    by_cases h : s = r
    · subst s; simp
    rw [Function.update_of_ne h]
    exact congrFun he ⟨s,h⟩
  · rintro rfl
    refine ⟨by simp,?_⟩
    funext s
    simp [Young.Bell.restrict,s.property]

theorem link_entry (r : Fin m) (i u : K) (b c : Words m K) :
    (link K r * (link K r)ᴴ) (u,b) (i,c) =
      if i = c r then if b = Function.update c r u then 1 else 0 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i = c r
  · simp only [ite_eq_left hi,← label_update]
    simp [link,hi,ite_and,eq_comm]
  simp [link,hi]

theorem replacement_entry (i u : K) (b c : Words m K) :
    replacement K m (u,b) (i,c) =
    ∑ r, if i = c r then if b = Function.update c r u then 1 else 0 else 0 := by
  rw [replacement,Matrix.sum_apply]
  exact sum_congr rfl fun r _ => link_entry _ _ _ _ _

def packet (a : Fin m → E) : (Labels K m → ℂ) →ₗ[ℂ] (K → Poly E K) where
  toFun v i := monC a (fun b => v (i,b))
  map_add' := by
    intro v w
    funext i
    exact (monC a).map_add (fun b => v (i,b)) (fun b => w (i,b))
  map_smul' := by
    intro z v
    funext i
    exact (monC a).map_smul z (fun b => v (i,b))

omit [DecidableEq K] in
theorem packet_apply (a : Fin m → E) (v : Labels K m → ℂ) (i : K) :
    packet a v i = monC a (fun b => v (i,b)) := rfl

omit [DecidableEq K] in
theorem packet_degree (a : Fin m → E) (v : Labels K m → ℂ) (i : K) :
    (packet a v i).IsHomogeneous m := monC_homogeneous _ _

theorem packet_single (a : Fin m → E) (i : K) (c : Words m K) (u : K) :
    packet a (Pi.single (i,c) 1) u = if u = i then mon a c else 0 := by
  by_cases h : u = i
  · subst u
    rw [packet_apply,ite_eq_left rfl,← monC_single]
    congr 1
    ext b
    simp [Pi.single_apply]
  simp [packet_apply,h,show (fun _ : Words m K => (0 : ℂ)) = 0 from rfl]

theorem packet_column (a : Fin m → E) (i : K) (c : Words m K) (u : K) :
    packet a (fun t => replacement K m t (i,c)) u =
      ∑ r, if i = c r then mon a (Function.update c r u) else 0 := by
  rw [packet_apply,monC_apply]
  simp only [replacement_entry,Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : i = c r
  · simp [h,ite_smul]
  simp [h]

end QuantumSwitch.Haar
