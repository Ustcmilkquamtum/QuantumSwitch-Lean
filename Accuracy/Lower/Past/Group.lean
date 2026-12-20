import Accuracy.Lower.Past.Split

/-!
# Grouping private histories by a full pattern or a prefix
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower.Reverse (stored half ref target)

variable {k n : ℕ} (C : Protocol k n) (s : Fin n)

def through (s : Fin n) (ω : Pattern n) (i : I s) : Flag := ω i

def suffix (ω : Pattern n) (z : Back k C.env s) : Tail C s :=
  (fun j => (ω j,z.1 j),z.2)

def divide : Pattern n × Back k C.env s ≃ (I s → Flag) × Tail C s where
  toFun p := (through s p.1,suffix C s p.1 p.2)
  invFun p := (splice p.1 (fun j => (p.2.1 j).1),fun j => (p.2.1 j).2,p.2.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    funext i
    simp [through,splice,suffix]
  right_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext i
      simp [through,splice,i.property]
    · funext j
      simp [suffix,splice,not_le_of_gt j.property]

theorem slice_wave (v : Rare.Vector C) (ω : Pattern n) (z : Back k C.env s) :
    slice C s (through s ω) (suffix C s ω z) v = front z (wave C ω v) := by
  funext x
  have he : history (through s ω) x (suffix C s ω z).1 =
      fun i => (ω i,(splice x.2 z.1 i).1,(splice x.2 z.1 i).2) := by
    funext i
    by_cases h : i ≤ s <;> simp [history,suffix,through,splice,h]
  rw [slice,he,front_apply,wave_apply]
  rfl

theorem slice_regroup {M : Type} [AddCommMonoid M]
    (D : (I s → Flag) → (Head k s → ℂ) → M) (v : Rare.Vector C) :
    (∑ φ : I s → Flag, ∑ t : Tail C s, D φ (slice C s φ t v)) =
      ∑ ω : Pattern n, ∑ z : Back k C.env s, D (through s ω) (front z (wave C ω v)) := by
  let f (p : (I s → Flag) × Tail C s) := D p.1 (slice C s p.1 p.2 v)
  have h := (divide C s).sum_comp f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simpa only [f,divide,Equiv.coe_fn_mk,slice_wave] using h.symm

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
