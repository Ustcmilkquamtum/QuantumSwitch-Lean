import Accuracy.Optimal.Moderate.BellMove
import Accuracy.Optimal.Moderate.Encoded

/-! # Resolving the private records by their classical flags -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k h g : ℕ} {G : Type} {X Y I J : Finset (Fin n)} {s t : Fin n}

abbrev Pattern (n : ℕ) := Words n Colour

def stained (c : Pattern n) (x : Site n → Fin k) : Words n (Ink k) :=
  fun i => (c i,x (stored i),x (half i))

def cloudIndex : (Pattern n × (Site n → Fin k) × G) ≃ (Pair k × Words n (Ink k) × G) where
  toFun z := ((z.2.1 ref,z.2.1 target),stained z.1 z.2.1,z.2.2)
  invFun z := (fun i => (z.2.1 i).1,unpair (fun i => i.elim z.1 (fun s => (z.2.1 s).2)),z.2.2)
  left_inv z := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    rcases i with (_|i)|(_|i) <;> rfl
  right_inv _ := rfl

def cloud (c : Pattern n) : Dense k n G →ₗ[ℂ] Wave n (Fin k) G where
  toFun v z := v (cloudIndex (c,z))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def render (v : Pattern n → Wave n (Fin k) G) : Dense k n G :=
  fun z => v (cloudIndex.symm z).1 (cloudIndex.symm z).2

theorem cloud_apply (c : Pattern n) (v : Dense k n G) (x : Site n → Fin k) (z : G) :
    cloud c v (x,z) = v ((x ref,x target),stained c x,z) := rfl

theorem cloud_render (c : Pattern n) (v : Pattern n → Wave n (Fin k) G) :
    cloud c (render v) = v c := by
  funext z
  change render v (cloudIndex (c,z)) = _
  simp [render]

theorem cloud_ext {u v : Dense k n G} (he : ∀ c, cloud c u = cloud c v) : u = v := by
  funext z
  obtain ⟨⟨c,x⟩,rfl⟩ := cloudIndex.surjective z
  exact congrFun (he c) x

variable [Fintype G]

theorem cloud_overlap (u v : Dense k n G) :
    overlap u v = ∑ c, overlap (cloud c u) (cloud c v) := by
  rw [overlap,← Equiv.sum_comp cloudIndex,Fintype.sum_prod_type]
  rfl

theorem cloud_weight (v : Dense k n G) :
    weight v = ∑ c, weight (cloud c v) := by
  rw [weight,← Equiv.sum_comp cloudIndex,Fintype.sum_prod_type]
  rfl


end QuantumSwitch.Accuracy.Optimal.Moderate
