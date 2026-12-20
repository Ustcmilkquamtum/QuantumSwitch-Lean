import QuantumSwitch.Haar.Product

/-! # Sesquilinear forms on two matrices and finite sums of modes -/

open Finset Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {E K L A : Type} [Fintype L] [DecidableEq L] [Nonempty L]

@[simp] theorem bip_zero (f : Cont L) : bip f 0 = 0 := by simp [bip]
@[simp] theorem bip_zero_left (f : Cont L) : bip 0 f = 0 := by simp [bip]

theorem bip_add (f g h : Cont L) : bip f (g+h) = bip f g + bip f h := by
  rw [bip,map_add,inner_add_right]; rfl

theorem bip_sub (f g h : Cont L) : bip f (g-h) = bip f g - bip f h := by
  rw [bip,map_sub,inner_sub_right]; rfl

theorem bip_smul (f g : Cont L) (z : ℂ) : bip f (z • g) = z * bip f g := by
  rw [bip,map_smul,inner_smul_right]; rfl

theorem bip_add_left (f g h : Cont L) : bip (f+g) h = bip f h + bip g h := by
  rw [bip,map_add,inner_add_left]; rfl

theorem bip_sub_left (f g h : Cont L) : bip (f-g) h = bip f h - bip g h := by
  rw [bip,map_sub,inner_sub_left]; rfl

theorem bip_smul_left (f g : Cont L) (z : ℂ) : bip (z • f) g = conj z * bip f g := by
  rw [bip,map_smul,inner_smul_left]; rfl

theorem bip_sum (f : Cont L) (s : Finset A) (g : A → Cont L) :
    bip f (∑ i ∈ s, g i) = ∑ i ∈ s, bip f (g i) := by
  simp only [bip,map_sum,inner_sum]

theorem bip_sum_left (s : Finset A) (f : A → Cont L) (g : Cont L) :
    bip (∑ i ∈ s, f i) g = ∑ i ∈ s, bip (f i) g := by
  rw [← bip_swap,bip_sum,map_sum]
  simp only [bip_swap]

theorem norm_bip_le (f g : Cont L) : ‖bip f g‖ ≤ ‖embedL L f‖ * ‖embedL L g‖ :=
  norm_inner_le_norm _ _

structure Form (F : BiPoly E K → BiPoly E K → ℂ) : Prop where
  add_left : ∀ p q r, F (p+q) r = F p r + F q r
  add_right : ∀ p q r, F p (q+r) = F p q + F p r
  smul_left : ∀ (z : ℂ) p q, F (z • p) q = conj z * F p q
  smul_right : ∀ (z : ℂ) p q, F p (z • q) = z * F p q

namespace Form

variable {F G : BiPoly E K → BiPoly E K → ℂ}

theorem left_zero (h : Form F) (p : BiPoly E K) : F 0 p = 0 := by
  simpa using h.smul_left 0 p p

theorem right_zero (h : Form F) (p : BiPoly E K) : F p 0 = 0 := by
  simpa using h.smul_right 0 p p

theorem of_maps (P Q : BiPoly E K →ₗ[ℂ] Cont L) :
    Form (fun p q => bip (P p) (Q q)) := by
  constructor
  · intro p q r; rw [map_add,bip_add_left]
  · intro p q r; rw [map_add,bip_add]
  · intro z p q; rw [map_smul,bip_smul_left]
  · intro z p q; rw [map_smul,bip_smul]

theorem scale (h : Form F) (z : ℂ) : Form (fun p q => z * F p q) := by
  constructor
  · intro p q r; rw [h.add_left,mul_add]
  · intro p q r; rw [h.add_right,mul_add]
  · intro c p q; rw [h.smul_left,mul_left_comm z]
  · intro c p q; rw [h.smul_right,mul_left_comm z]

theorem zero : Form (fun (_ _ : BiPoly E K) => 0) := by constructor <;> simp

theorem ext_tensor {A B C D : Submodule ℂ (Poly E K)}
    (h : Form F) (k : Form G)
    (he : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D,
      F (pureTensor a b) (pureTensor c d) = G (pureTensor a b) (pureTensor c d))
    {p q : BiPoly E K} (hp : p ∈ tensorSpace A B) (hq : q ∈ tensorSpace C D) :
    F p q = G p q := by
  refine tensor_induction (P := fun p => F p q = G p q) ?_ ?_ ?_ ?_ hp
  · rw [h.left_zero,k.left_zero]
  · intro a b ha hb; rw [h.add_left,k.add_left,ha,hb]
  · intro z a ha; rw [h.smul_left,k.smul_left,ha]
  intro a ha b hb
  refine tensor_induction (P := fun q => F (pureTensor a b) q = G (pureTensor a b) q)
    ?_ ?_ ?_ (he a ha b hb) hq
  · rw [h.right_zero,k.right_zero]
  · intro u v hu hv; rw [h.add_right,k.add_right,hu,hv]
  · intro z u hu; rw [h.smul_right,k.smul_right,hu]

end Form
end QuantumSwitch.Haar
